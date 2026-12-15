module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e1_eta_chart_retag_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e2_eta_physical_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e4_cross_chart_alpha_arrows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h4e4_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem h4e4_tendsto0 {F : Point → Point} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0) :
    Tendsto F (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
  have h := hF.continuousAt.tendsto
  rwa [h0] at h

private theorem h4e4_pb_congr_metric {G : Point → Point} {g₁ g₂ : MetricField} {x : Point}
    (hG : ContinuousAt G x) (h : g₁ =ᶠ[𝓝 (G x)] g₂) :
    ActualNonlinearMetricPullback.pullback G g₁ =ᶠ[𝓝 x]
      ActualNonlinearMetricPullback.pullback G g₂ := by
  filter_upwards [hG.tendsto.eventually h] with y hy
  simp only [ActualNonlinearMetricPullback.pullback, hy]

/-- Vertical-rigidity radius for a target object read in a canonical normal chart. -/
private theorem h4e4_rigid
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    {Λ : ℂ} {κ : Type} [Fintype κ] {Q : IndependentOperatorTuple κ}
    {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hQ : IsIndependentOperatorObjectV2 Λ Q) (hRec : CalibratedAffineRecovers (opToCalibratedAffine Q) g)
    (hg : IsMarkedEinsteinGerm Λ g)
    (hAdm : j6eCalPullbackAdm Λ (opToCalibratedAffine Q) g hN ρ E φ ψ) :
    ∃ ρQ > 0, ∀ {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι) (g₁ : MetricField),
      IsIndependentOperatorObjectV2 Λ O → CalibratedAffineRecovers (opToCalibratedAffine O) g₁ →
      IsMarkedEinsteinGerm Λ g₁ →
      ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρQ →
      ∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q) ρ' E φ ψ h₁ A₁ →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q) ρ' E φ ψ h₂ A₂ →
        h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q) (h₁, A₁) (h₂, A₂) := by
  rcases hj6a.2.2.2.2.2 Λ κ Q g hQ hRec hg with ⟨κr, hfinr, _, Sr, _, _, _, _, _, _, hRay⟩
  rcases h83pb.1 Λ κr hfinr Sr hRay.1.1 g hRay.1.2.1 hN ρ E φ ψ hAdm.1 with ⟨ρa, _, _, hRayAdm⟩
  rcases h57.2.1.2 Λ κ κr hfinr (opToCalibratedAffine Q) Sr g (h4e4_cal hQ) hRec hRay.1.1 hRay.1.2.1
      hN ρa E φ ψ hRayAdm with ⟨ρQ, hρQ, _, _, hEquiv, _⟩
  refine ⟨ρQ, hρQ, ?_⟩
  intro ι _ O g₁ hO hRecO hg₁ ρ' hρ' hρ'le
  rcases hj6a.2.2.2.2.2 Λ ι O g₁ hO hRecO hg₁ with ⟨κo, hfino, _, So, _, _, _, _, _, _, hRayO⟩
  exact (hEquiv ι κo hfino (opToCalibratedAffine O) So g₁ (h4e4_cal hO) hRecO hRayO.1.1 hRayO.1.2.1
    ρ' hρ' hρ'le).2.1

theorem S_j_6e_h4e4_cross_chart_alpha_arrows_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh4e1 : T_j_6e_h4e1_eta_chart_retag_v1)
    (hh4e2 : T_j_6e_h4e2_eta_physical_comp_v1) :
    T_j_6e_h4e4_cross_chart_alpha_arrows_v1 := by
  intro Can β hCan hβ Λ ιB αB _ _ O_B root_B hO_B g_B hg_B η_B h_CanEta_B h_alpha_B B_B M_readB M_gB
    hηB hCEB hCEBη hAlBeq hAlBC
  subst hAlBeq
  have hB := hβ Λ O_B root_B hO_B
  have hMr := hCan Λ B_B.gE B_B.hgE
  have hMg := hCan Λ g_B hg_B
  have hβbB : B_B.data.h_beta.base = id := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTail := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρO : 0 < B_B.data.ρ_O := hTail.2.2.2.2.2.1
  have hAdmO := hTail.2.2.2.2.2.2.2.1
  have hAdmQr := hTail.2.2.2.2.2.2.2.2.2.1
  have hAdmG := hMg.2.2.2.2.2.1
  have hρcan : 0 < M_gB.ρ_can := hAdmG.1.1.1
  have hgcan : IsMarkedEinsteinGerm Λ M_gB.g_can := hMg.2.1
  have hQg : IsIndependentOperatorObjectV2 Λ M_gB.Q_can := hMg.2.2.1.2.2.2.2.2.2.1
  have hQr : IsIndependentOperatorObjectV2 Λ M_readB.Q_can := hMr.2.2.1.2.2.2.2.2.2.1
  have hWo : IsOpen M_gB.W_can := hMg.2.2.2.2.2.2.1
  have h0W : (0 : MPt) ∈ M_gB.W_can := hMg.2.2.2.2.2.2.2.1
  -- `η_B` as a fixed-mark isometry onto the chart metric `M_gB.g_can`
  have hηB' : IsFixedMarkIsometryVia η_B B_B.gE M_gB.g_can := by
    rcases hηB with ⟨ηan, η0, ηD, ηpb⟩
    refine ⟨ηan, η0, ηD, ?_⟩
    exact (h4e4_pb_congr_metric ηan.continuousAt (by rw [η0]; exact hMg.1)).trans ηpb
  have hIsoCE : IsFixedMarkIsometryVia h_CanEta_B.base B_B.gE M_gB.g_can :=
    hh4e1.2 _ _ η_B _ hηB' hCEBη
  have hAlBb : (h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B).base =
      h_CanEta_B.base := by
    funext x
    show h_CanEta_B.base (B_B.data.h_beta.base x) = h_CanEta_B.base x
    simp only [hβbB, id_eq]
  have hIsoAl : IsFixedMarkIsometryVia
      (h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B).base
      B_B.gE M_gB.g_can := by
    rw [hAlBb]; exact hIsoCE
  -- B-side uniform radii
  rcases hh3a1.2 Can β hCan hβ Λ O_B root_B hO_B with ⟨δaff, hδaff, hδaff_le, _, hAffNat, _⟩
  rcases hh4e2.1 Λ (opToCalibratedAffine M_readB.Q_can) (opToCalibratedAffine M_gB.Q_can)
      B_B.gE M_gB.g_can M_readB.hN_can M_gB.hN_can B_B.data.ρ_O M_gB.ρ_can M_readB.E_can M_gB.E_can
      M_readB.φ_can M_readB.ψ_can M_gB.φ_can M_gB.ψ_can h_CanEta_B B_B.hgE hgcan
      (h4e4_cal hQr) (h4e4_cal hQg) hAdmQr hAdmG hρO hρcan hCEB hIsoCE with
    ⟨δ1, hδ1, _, _, hRC1⟩
  rcases hh4e2.1 Λ (opToCalibratedAffine O_B) (opToCalibratedAffine M_gB.Q_can)
      B_B.gE M_gB.g_can M_readB.hN_can M_gB.hN_can B_B.data.ρ_O M_gB.ρ_can M_readB.E_can M_gB.E_can
      M_readB.φ_can M_readB.ψ_can M_gB.φ_can M_gB.ψ_can _ B_B.hgE hgcan
      (h4e4_cal hO_B) (h4e4_cal hQg) hAdmO hAdmG hρO hρcan hAlBC hIsoAl with
    ⟨δ2, hδ2, _, _, hRC2⟩
  have hRecG : CalibratedAffineRecovers (opToCalibratedAffine M_gB.Q_can) M_gB.g_can :=
    hh3b2.2.2.1 hρcan hAdmG
  rcases h4e4_rigid h57 h83pb hj6a hQg hRecG hgcan hAdmG with ⟨ρQ, hρQ, hRigid⟩
  -- neighbourhood for `y₂ ∈ W_can` and `h_CanEta_B.base = η_B` near `x₂`
  have hAlC := hAlBC
  have hαT := h4e4_tendsto0 hAlC.1 hAlC.2.1
  have hN1 : ∀ᶠ y in 𝓝 (0 : Point),
      (h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B).base y ∈ M_gB.W_can ∧
      h_CanEta_B.base =ᶠ[𝓝 y] η_B :=
    (hαT.eventually (hWo.mem_nhds h0W)).and hCEBη.eventuallyEq_nhds
  have hφr := h4e4_tendsto0 hAdmQr.1.2.2.1 hAdmQr.1.2.2.2.1
  rcases Metric.mem_nhds_iff.mp (hφr.eventually hN1) with ⟨δ3, hδ3, hδ3sub⟩
  let ρgB : ℝ := min ρQ M_gB.ρ_can
  have hρgB : 0 < ρgB := lt_min hρQ hρcan
  have hρgB_can : ρgB ≤ M_gB.ρ_can := min_le_right _ _
  have hρgB_Q : ρgB ≤ ρQ := min_le_left _ _
  let δs : ℝ := min (min δaff δ1) (min δ2 (min δ3 ρgB))
  have hδs : 0 < δs := lt_min (lt_min hδaff hδ1) (lt_min hδ2 (lt_min hδ3 hρgB))
  have hδs_aff : δs ≤ δaff := (min_le_left _ _).trans (min_le_left _ _)
  have hδs_1 : δs ≤ δ1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδs_2 : δs ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_3 : δs ≤ δ3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδs_g : δs ≤ ρgB := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρgB, δs, hρgB, hρgB_can, hδs, hδs_aff.trans hδaff_le, hδs_g, ?_⟩
  intro ιA αA _ _ O_A root_A hO_A g_A hg_A h_CanEta_A h_CanEtaInv_A h_alpha_A f B_A M_readA M_gA
    _ hCEiA hInvComp hAlAeq hAlAC hfP hball
  subst hAlAeq
  have hA := hβ Λ O_A root_A hO_A
  have hMgA := hCan Λ g_A hg_A
  have hMrA := hCan Λ B_A.gE B_A.hgE
  have hβbA : B_A.data.h_beta.base = id := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQgA : IsIndependentOperatorObjectV2 Λ M_gA.Q_can := hMgA.2.2.1.2.2.2.2.2.2.1
  have hQrA : IsIndependentOperatorObjectV2 Λ M_readA.Q_can := hMrA.2.2.1.2.2.2.2.2.2.1
  have hParts := (h57.2.1.1 _ _ (opToCalibratedAffine O_A) (opToCalibratedAffine O_B) B_B.data.ρ_O
    M_readB.E_can M_readB.φ_can M_readB.ψ_can f.affHom f.spin).1 hfP
  have hφψ : M_readB.φ_can (M_readB.ψ_can (f.affHom.base 0)) = f.affHom.base 0 := hParts.1.2.2.1
  have hbAff : M_readB.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δaff :=
    Metric.ball_subset_ball hδs_aff hball
  have hAff := hAffNat O_A root_A hO_A B_B.data.ρ_O f.affHom f.spin hρO le_rfl hfP hbAff
  obtain ⟨hRf, hRfb, hRfP⟩ : ∃ hRf : CalibratedAffineHom (Fin M_readA.n_can) (Fin M_readB.n_can),
      hRf.base = f.affHom.base ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M_readA.Q_can)
        (opToCalibratedAffine M_readB.Q_can) B_B.data.ρ_O M_readB.E_can M_readB.φ_can M_readB.ψ_can
        hRf f.spin :=
    ⟨_, hAff.1, hAff.2.2.1⟩
  -- (P2) left composition with `Can(η_A)⁻¹`
  have hP2 := hh4e2.2.1 Λ (opToCalibratedAffine M_gA.Q_can) (opToCalibratedAffine M_readA.Q_can)
    (opToCalibratedAffine M_readB.Q_can) B_B.gE M_readB.hN_can B_B.data.ρ_O B_B.data.ρ_O
    M_readB.E_can M_readB.φ_can M_readB.ψ_can h_CanEtaInv_A hRf f.spin
    (h4e4_cal hQgA) (h4e4_cal hQrA) hCEiA hAdmQr le_rfl hRfP
  have hb0 : (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A hRf).base 0 =
      f.affHom.base 0 := hP2.1.trans (congrFun hRfb 0)
  -- (P3) right composition with `Can(η_B)` into the chart of `g_B`
  have hR3 := hRC1 (opToCalibratedAffine M_gA.Q_can) B_B.data.ρ_O
    (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A hRf) f.spin
    (h4e4_cal hQgA) le_rfl hP2.2 (by rw [hb0]; exact Metric.ball_subset_ball hδs_1 hball)
  have hCanFP := hR3.2 ρgB hρgB_can (by rw [hb0]; exact Metric.ball_subset_ball hδs_g hball)
  -- top path `α_B ∘ f`
  have hR2 := hRC2 (opToCalibratedAffine O_A) B_B.data.ρ_O f.affHom f.spin (h4e4_cal hO_A) le_rfl hfP
    (Metric.ball_subset_ball hδs_2 hball)
  have hTop := hR2.2 ρgB hρgB_can (Metric.ball_subset_ball hδs_g hball)
  -- bottom path `h_CanF_AB ∘ α_A`
  have hBot := (hh4e2.2.1 Λ (opToCalibratedAffine O_A) (opToCalibratedAffine M_gA.Q_can)
    (opToCalibratedAffine M_gB.Q_can) M_gB.g_can M_gB.hN_can M_gB.ρ_can ρgB
    M_gB.E_can M_gB.φ_can M_gB.ψ_can _ _ f.spin
    (h4e4_cal hO_A) (h4e4_cal hQgA) hAlAC hAdmG hρgB_can hCanFP).2
  -- neighbourhood data at `x₂`
  have hN1x : ((h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B).base
        (M_readB.φ_can (M_readB.ψ_can (f.affHom.base 0))) ∈ M_gB.W_can ∧
      h_CanEta_B.base =ᶠ[𝓝 (M_readB.φ_can (M_readB.ψ_can (f.affHom.base 0)))] η_B) :=
    hδ3sub (Metric.ball_subset_ball hδs_3 hball)
  rw [hφψ] at hN1x
  -- germ equality of the two paths
  have e1 : ∀ x, (h4CompAffHom (opToCalibratedAffine O_B) f.affHom
      (h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B)).base x =
      h_CanEta_B.base (f.affHom.base x) := by
    intro x
    show h_CanEta_B.base (B_B.data.h_beta.base (f.affHom.base x)) = _
    simp only [hβbB, id_eq]
  have e2 : ∀ x, (h4CompAffHom (opToCalibratedAffine M_gA.Q_can)
      (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) B_A.data.h_beta h_CanEta_A)
      (h4CompAffHom (opToCalibratedAffine M_readB.Q_can)
        (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A hRf) h_CanEta_B)).base x =
      h_CanEta_B.base (f.affHom.base (h_CanEtaInv_A.base (h_CanEta_A.base x))) := by
    intro x
    show h_CanEta_B.base (hRf.base (h_CanEtaInv_A.base (h_CanEta_A.base (B_A.data.h_beta.base x)))) = _
    simp only [hβbA, hRfb, id_eq]
  have hBaseEq : (h4CompAffHom (opToCalibratedAffine O_B) f.affHom
      (h4CompAffHom (opToCalibratedAffine M_readB.Q_can) B_B.data.h_beta h_CanEta_B)).base =ᶠ[𝓝 (0 : Point)]
      (h4CompAffHom (opToCalibratedAffine M_gA.Q_can)
        (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) B_A.data.h_beta h_CanEta_A)
        (h4CompAffHom (opToCalibratedAffine M_readB.Q_can)
          (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A hRf) h_CanEta_B)).base := by
    filter_upwards [hInvComp] with x hx
    rw [e1, e2]
    exact congrArg (fun y => h_CanEta_B.base (f.affHom.base y)) hx.symm
  have hRecOA : CalibratedAffineRecovers (opToCalibratedAffine O_A) B_A.gE := hA.1
  have hGermTB := hRigid O_A B_A.gE hO_A hRecOA B_A.hgE ρgB hρgB hρgB_Q _ _ f.spin f.spin hTop hBot hBaseEq rfl
  have hRecQgA : CalibratedAffineRecovers (opToCalibratedAffine M_gA.Q_can) g_A := hMgA.2.2.2.2.1
  have hGermF := hRigid M_gA.Q_can g_A hQgA hRecQgA hg_A ρgB hρgB hρgB_Q _ _ f.spin f.spin
    hCanFP hCanFP Filter.EventuallyEq.rfl rfl
  -- base germ of `h_CanF_AB`
  have hG0 : f.affHom.base (h_CanEtaInv_A.base 0) = f.affHom.base 0 := by rw [hCEiA.2.1]
  have hNear' : h_CanEta_B.base =ᶠ[𝓝 (f.affHom.base (h_CanEtaInv_A.base 0))] η_B := by
    rw [hG0]; exact hN1x.2
  have hc1 : ContinuousAt f.affHom.base (h_CanEtaInv_A.base 0) := by
    rw [hCEiA.2.1]; exact hParts.1.1.continuousAt
  have hGc : ContinuousAt (fun u => f.affHom.base (h_CanEtaInv_A.base u)) 0 :=
    hc1.comp hCEiA.1.continuousAt
  have hCanFb : (h4CompAffHom (opToCalibratedAffine M_readB.Q_can)
      (h4CompAffHom (opToCalibratedAffine M_readA.Q_can) h_CanEtaInv_A hRf) h_CanEta_B).base
      =ᶠ[𝓝 (0 : MPt)] (fun u => η_B (f.affHom.base (h_CanEtaInv_A.base u))) := by
    filter_upwards [hGc.tendsto.eventually hNear'] with u hu
    show h_CanEta_B.base (hRf.base (h_CanEtaInv_A.base u)) = η_B (f.affHom.base (h_CanEtaInv_A.base u))
    rw [hRfb]
    exact hu
  exact ⟨hRf, _, hRfb ▸ Filter.EventuallyEq.rfl, hCanFb, hGermF, hN1x.1, hR2.1, hCanFP, hTop, hBot, hGermTB⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
