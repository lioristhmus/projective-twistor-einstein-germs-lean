module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_two_actual_beta_squares_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_exact_transport_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_literal_tau_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_clause_1b_transport_square_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c_clause_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c_clause_recovery_congr {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR

/-- Compose the two actual β squares and the exact transport, preserving
the two chosen fixed-mark legs and the independent ambient germ equality.
The statement is the unchanged frozen Clause (1b). -/
theorem S_j_6e_h3c_clause_1b_transport_square_v1_v1
    (h83 : T_8_3_ray_affine_pullback_v1)
    (hRes : T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1)
    (hTwo : T_j_6e_h3c_two_actual_beta_squares_v1)
    (hTrans : T_j_6e_h3c3_exact_transport_assembly_v1)
    (hLit : T_j_6e_h3c3_literal_tau_square_v1) :
    T_j_6e_h3c_clause_1b_transport_square_v1 := by
  intro Can1 Can2 β1 β2 hCan1 hCan2 hβ1 hβ2 Λ ι₂ α₂ _ _ O₂ root₂ hO₂
    B12 B22 M12 M22 hTau2 hTauInv2 L2 hTau2C hTau2B _ _ _ _ _ hValidL2
  have hM12 := hCan1 Λ B12.gE B12.hgE
  have hM22 := hCan2 Λ B22.gE B22.hgE
  have hQ12 : IsIndependentOperatorObjectV2 Λ M12.Q_can := hM12.2.2.1.2.2.2.2.2.2.1
  have hQ22 : IsIndependentOperatorObjectV2 Λ M22.Q_can := hM22.2.2.1.2.2.2.2.2.2.1
  obtain ⟨rView, rTr, δβ, hδβ, hδβTr, hρTr, hTrView, hView1,
    hAdm12, hAdmLS, hAdm22, hAdmLT, _, _, _, hDoβ⟩ :=
    hTwo Can1 Can2 β1 β2 hCan1 hCan2 hβ1 hβ2 Λ O₂ root₂ hO₂ hTau2 hTauInv2 L2 hValidL2
  let _ : Fintype M12.κ_can := M12.fintype_can
  have hCore12 := hM12.2.2.1
  have hAdmCan12 := hM12.2.2.2.2.2.1
  obtain ⟨ρRay, _, _, hRayAdm⟩ :=
    h83.1 Λ M12.κ_can M12.fintype_can M12.S_can hCore12.1 M12.g_can hCore12.2.1
      M12.hN_can M12.ρ_can M12.E_can M12.φ_can M12.ψ_can hAdmCan12.1
  obtain ⟨h012, h022, hL2⟩ := hValidL2
  have hW12 : IsOpen M12.W_can := hM12.2.2.2.2.2.2.1
  have hW22 : IsOpen M22.W_can := hM22.2.2.2.2.2.2.1
  have hMov12 := hM12.2.2.2.2.2.2.2.2.1
  have hMov22 := hM22.2.2.2.2.2.2.2.2.1
  have hFlat12 := hM12.2.2.2.2.2.2.2.2.2.1
  have hFlat22 := hM22.2.2.2.2.2.2.2.2.2.1
  obtain ⟨δτ, hδτ, _, hDoTransport⟩ :=
    hTrans M12.Q_can M22.Q_can (M12.oldQ_can 0 h012) (M22.oldQ_can 0 h022)
      hTau2 hTauInv2 L2 M12.S_can M12.g_can M12.hN_can B12.data.ρ_O rView rTr ρRay
      M12.E_can M12.φ_can M12.ψ_can M12.W_can M22.W_can M22.f_can
      hQ12 hQ22 hTau2C hTau2B hL2 hρTr hTrView hView1 hAdm12 hAdmLS hAdm22 hAdmLT
      hCore12.1 hCore12.2.1 hRayAdm hW12 h012 hW22 h022
      (fun x hx => ⟨(hMov12 x hx).1, M12.W_can, M12.f_can, hW12.mem_nhds hx, hW12,
        (fun u hu => (hMov12 u hu).2.2), hFlat12⟩)
      hMov22 hFlat22
  have hAdm12Tr := hRes hAdm12 hρTr hTrView
  obtain ⟨δG, hδG, _, hDoGerm⟩ :=
    hLit (opToCalibratedAffine M12.Q_can) (opToCalibratedAffine M22.Q_can)
      hTau2 M12.S_can M12.g_can M12.hN_can rTr ρRay M12.E_can M12.φ_can M12.ψ_can
      (h3c_clause_cal hQ12) (h3c_clause_cal hQ22) hTau2C hTau2B
      hρTr hAdm12Tr hAdm22 hCore12.1 hCore12.2.1 hRayAdm
  let δ := min δβ (min δτ δG)
  have hδ : 0 < δ := lt_min hδβ (lt_min hδτ hδG)
  have hδLeβ : δ ≤ δβ := min_le_left _ _
  have hδLeτ : δ ≤ δτ := (min_le_right _ _).trans (min_le_left _ _)
  have hδLeG : δ ≤ δG := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rTr, δ, hδ, hδLeβ.trans hδβTr, hTrView.trans hView1, ?_⟩
  intro ι₁ α₁ _ _ O₁ root₁ hO₁ B11 B21 M11 M21
    hTau1 hTauInv1 L1 hTau1C hTau1B hTauInv1C hTauInv1B _ _ _ hValidL1
    γ₁ γ₂ α₂' _ _ _ f oldO₂_x2 r1 r2 C1 C2 x2 hBall hAnc1 hAnc2 hfRoot
  have hM11 := hCan1 Λ B11.gE B11.hgE
  have hM21 := hCan2 Λ B21.gE B21.hgE
  let _ : Fintype M11.κ_can := M11.fintype_can
  have hCore11 := hM11.2.2.1
  have hQ11 : IsIndependentOperatorObjectV2 Λ M11.Q_can := hCore11.2.2.2.2.2.2.1
  have hQ21 : IsIndependentOperatorObjectV2 Λ M21.Q_can := hM21.2.2.1.2.2.2.2.2.2.1
  have hRec11 := h3c_clause_recovery_congr hM11.2.2.2.2.1 hM11.1
  let hPinned1 := h4CompAffHom (opToCalibratedAffine O₁) B11.data.h_betaInv
    (h4CompAffHom (opToCalibratedAffine O₂) f.affHom B12.data.h_beta)
  let hPinned2 := h4CompAffHom (opToCalibratedAffine O₁) B21.data.h_betaInv
    (h4CompAffHom (opToCalibratedAffine O₂) f.affHom B22.data.h_beta)
  obtain ⟨h011, h021, hy12, hy22, hx12, hx22, hBase1, hBase2, hPhys1, hPhys2, hSq1, hSq2⟩ :=
    hDoβ O₁ root₁ hO₁ f oldO₂_x2 C1 C2 (Metric.ball_subset_ball hδLeβ hBall) hAnc1 hAnc2 hfRoot
  obtain ⟨_, _, hL1⟩ := hValidL1
  have hL1AtOutput : IsValidJ6eFixedMarkLegData Λ M11.Q_can M21.Q_can hTau1 hTauInv1
      (M11.oldQ_can 0 h011) (M21.oldQ_can 0 h021) L1 := hL1
  obtain ⟨_, _, _, _, hGerm⟩ :=
    hDoGerm (opToCalibratedAffine M11.Q_can) (opToCalibratedAffine M21.Q_can) hTau1 M11.S_can M11.g_can
      (h3c_clause_cal hQ11) (h3c_clause_cal hQ21) hTau1C hTau1B hRec11 hCore11.1 hCore11.2.1
      hPinned1 hPinned2 f.affHom.base f.spin B12.data.ρ_O hBase1 hBase2
      (Metric.ball_subset_ball hδLeG hBall) hPhys1 hPhys2
  have hTransport := hDoTransport
    M11.Q_can M21.Q_can (M11.oldQ_can 0 h011) (M21.oldQ_can 0 h021) hTau1 hTauInv1 L1
    hQ11 hQ21 hTau1C hTau1B hTauInv1C hTauInv1B hL1AtOutput
    M11.S_can M11.g_can hRec11 hCore11.1 hCore11.2.1
    hPinned1 hPinned2 f.affHom.base f.spin (M12.oldQ_can x2 hx12) (M22.oldQ_can x2 hx22)
    hBase1 hBase2 (Metric.ball_subset_ball hδLeτ hBall) hPhys1 hPhys2
  exact ⟨hPinned1, hPinned2, h011, h021, hy12, hy22, hx12, hx22,
    hBase1, hBase2, hGerm, hSq1, hSq2, hTransport⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
