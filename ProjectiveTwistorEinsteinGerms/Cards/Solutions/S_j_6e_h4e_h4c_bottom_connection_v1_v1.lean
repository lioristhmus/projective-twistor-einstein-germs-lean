module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e2_eta_physical_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e4_cross_chart_alpha_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_eta_moving_bottom_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refinement_vertical_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_bottom_connection_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 600000 in
theorem S_j_6e_h4e_h4c_bottom_connection_v1_v1
    (hTransfer : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hResize : T_j_6e_h4e2_eta_physical_comp_v1)
    (hCross : T_j_6e_h4e4_cross_chart_alpha_arrows_v1)
    (hBottom : T_j_6e_h4e_eta_moving_bottom_path_v1)
    (hUnique : T_j_6e_h4e_refinement_vertical_uniqueness_v1) :
    T_j_6e_h4e_h4c_bottom_connection_v1 := by
  intro Can β hCan _ hβ Λ ιB αB _ _ O_B root_B hO_B g_B hg_B η_B
    h_CanEta_B h_alpha_B h_alphaInv_B alphaLeg_B B_B M_readB M_gB
    hηB hCanEtaB hEtaB hAlBeq hAlBC _ _ ρcap hcap
  rcases hCross Can β hCan hβ Λ O_B root_B hO_B g_B hg_B η_B
      h_CanEta_B h_alpha_B hηB hCanEtaB hEtaB hAlBeq hAlBC with
    ⟨ρe, δe, hρe, hρe_le, hδe, hδe_le, _, hCrossAt⟩
  have hMgB := hCan Λ g_B hg_B
  have hQgB : IsIndependentOperatorObjectV2 Λ M_gB.Q_can := hMgB.2.2.1.2.2.2.2.2.2.1
  have hAdmB := hMgB.2.2.2.2.2.1
  have hRecB : CalibratedAffineRecovers (opToCalibratedAffine M_gB.Q_can) M_gB.g_can :=
    hTransfer.2.2.1 hAdmB.1.1.1 hAdmB
  rcases hUnique hQgB hRecB hMgB.2.1 hAdmB with ⟨ρu, hρu, hUniqueAt⟩
  let ρ := min ρe (min ρu ρcap)
  let δ := min δe ρ
  have hρ : 0 < ρ := lt_min hρe (lt_min hρu hcap)
  have hρ_can : ρ ≤ M_gB.ρ_can := (min_le_left _ _).trans hρe_le
  have hρ_cap : ρ ≤ ρcap := (min_le_right _ _).trans (min_le_right _ _)
  have hρ_uni : ρ ≤ ρu := (min_le_right _ _).trans (min_le_left _ _)
  have hδ : 0 < δ := lt_min hδe hρ
  refine ⟨ρ, δ, hρ, hρ_can, hρ_cap, hδ, (min_le_left _ _).trans hδe_le, min_le_right _ _, ?_⟩
  intro ιA αA γ₁ γ₂ αB' _ _ _ _ _ O_A root_A hO_A g_A hg_A η_A
    h_CanEta_A h_CanEtaInv_A h_alpha_A h_alphaInv_A alphaLeg_A f oldOB_x2 rA rB CA_f CB_f
    B_A M_readA M_gA _ hEtaAC hEtaInvAC _ hInvComp _ hAlAeq hAlAC hAlInvAC hLegA hb _ _ hf
  rcases hLegA with ⟨h0_gA, hLegA⟩
  have hA := hβ Λ O_A root_A hO_A
  have hQgA : IsIndependentOperatorObjectV2 Λ M_gA.Q_can := (hCan Λ g_A hg_A).2.2.1.2.2.2.2.2.2.1
  rcases hCrossAt O_A root_A hO_A g_A hg_A h_CanEta_A h_CanEtaInv_A h_alpha_A f
      hEtaAC hEtaInvAC hInvComp hAlAeq hAlAC hf.1
      (Metric.ball_subset_ball (min_le_left _ _) hb) with
    ⟨hRf, hCanF, hRfb, hCanFb, hCanG, hy₂, hψ, hhCan_e, hhTop_e, hhBot_e, hGerm⟩
  let y₂ := h_alpha_B.base (f.affHom.base 0)
  let C_OA := opToCalibratedAffine O_A
  let C_OB := opToCalibratedAffine O_B
  let C_QA := opToCalibratedAffine M_gA.Q_can
  let C_QB := opToCalibratedAffine M_gB.Q_can
  let hTop := h4CompAffHom C_OB f.affHom h_alpha_B
  let hBot := h4CompAffHom C_QA h_alpha_A hCanF
  have hCan0 : hCanF.base 0 = y₂ := by
    have hEq := hGerm.1.1.self_of_nhds
    change y₂ = hCanF.base (h_alpha_A.base 0) at hEq
    rw [hAlAC.2.1] at hEq
    exact hEq.symm
  have hBot0 : hBot.base 0 = y₂ := by
    change hCanF.base (h_alpha_A.base 0) = y₂
    rw [hAlAC.2.1, hCan0]
  have hBall : M_gB.ψ_can y₂ ∈ Metric.ball (0 : Point) ρ := by
    change M_gB.ψ_can (h_alpha_B.base (f.affHom.base 0)) ∈ Metric.ball (0 : Point) ρ
    rw [hψ]
    exact Metric.ball_subset_ball (min_le_right _ _) hb
  have hhCan := hResize.2.2 C_QA C_QB ρe ρ M_gB.E_can M_gB.φ_can M_gB.ψ_can
    hCanF f.spin hhCan_e (hCan0.symm ▸ hBall)
  have hhTop := hResize.2.2 C_OA C_QB ρe ρ M_gB.E_can M_gB.φ_can M_gB.ψ_can
    hTop f.spin hhTop_e hBall
  have hhBot := hResize.2.2 C_OA C_QB ρe ρ M_gB.E_can M_gB.φ_can M_gB.ψ_can
    hBot f.spin hhBot_e (hBot0.symm ▸ hBall)
  have hLocal := hMgB.2.2.2.2.2.2.2.2.1
  obtain ⟨hSky, hClock, _, _, _⟩ := hLocal y₂ hy₂
  have hFlat : ∀ x ∈ M_gB.W_can,
      f1IsConeLocalSystemIso (M_gB.Q_can.coneLocSys x) f1TrivialConeLocalSystem (M_gB.f_can x) ∧
      M_gB.f_can x ((false, false), false) f1CalibratedConePt = M_gB.Q_can.coneFrame x ∧
      M_gB.Q_can.coneFrame x ≠ 0 :=
    fun x hx => (hLocal x hx).2.2
  refine ⟨hRf, hCanF, h0_gA, hy₂, hRfb, hCanFb, hCanG, hψ, hhCan, hhTop, hhBot, hGerm, ?_⟩
  exact hBottom Λ O_A M_gA.Q_can M_gB.Q_can root_A (M_gA.oldQ_can 0 h0_gA)
    h_alpha_A h_alphaInv_A alphaLeg_A M_gB.g_can M_gB.hN_can ρ M_gB.ρ_can
    M_gB.E_can M_gB.φ_can M_gB.ψ_can hCanF f.spin y₂ (M_gB.oldQ_can y₂ hy₂)
    M_gB.W_can M_gB.f_can hO_A hQgA hQgB hAlAC hAlInvAC hLegA hρ hρ_can hAdmB
    hMgB.2.2.2.2.2.2.1 hy₂ hSky hClock hFlat hMgB.2.2.2.2.2.2.2.2.2.1
    hCan0 hhCan hhBot
    (fun {m} O_b h_from h₁ h₂ hO_b hFrom hFromBase h₁P h₂P h₁Base h₂Base =>
      hUniqueAt hO_A B_A.hgE hA.1 ρ hρ hρ_uni f.spin hBot.base
        (m := m) O_b h_from h₁ h₂ hO_b hFrom hFromBase h₁P h₂P h₁Base h₂Base)

end ProjectiveTwistorEinsteinGerms.Cards

end
