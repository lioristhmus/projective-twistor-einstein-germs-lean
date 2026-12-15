module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b_moving_actual_nat_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c2_chart_generic_can_aff_nat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_actual_beta_square_in_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_j_6e_h3c_actual_beta_square_in_chart_v1_v1
    (hRec : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b : T_j_6e_h3b_moving_actual_nat_square_v1)
    (h3c2 : T_j_6e_h3c2_chart_generic_can_aff_nat_v1) :
    T_j_6e_h3c_actual_beta_square_in_chart_v1 := by
  intro Can β hCan hβ Λ ι₂ α₂ _ _ O₂ root₂ hO₂ g hN ρ E φ ψ B₂ M₂
    hEin hρ hAdmO₂ hAdmSrc₂ hAdmQ₂ hAdmTgt₂
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  have hRecO₂ := hRec.2.2.1 hρ hAdmO₂
  have hRecQ₂ := hRec.2.2.1 hρ hAdmQ₂
  obtain ⟨δ_aff, hδaff_pos, hδaff_le, hδaff_W, hAffNat⟩ :=
    h3c2 Can β hCan hβ Λ O₂ root₂ hO₂ g hN ρ E φ ψ hEin hRecO₂ hRecQ₂ hρ hAdmO₂ hAdmQ₂
  rcases hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨h0_M₂, _, hBetaLeg₂, _⟩
  have hB₂_tail := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWbeta₂_o : IsOpen B₂.data.W_beta := hB₂_tail.1
  have h0_Wbeta₂ : (0 : MPt) ∈ B₂.data.W_beta := hB₂_tail.2.1
  have hWbeta₂_sub : B₂.data.W_beta ⊆ M₂.W_can := hB₂_tail.2.2.1
  have hMovB₂ := hB₂_tail.2.2.2.2.1
  have hMovM₂ := hM₂.2.2.2.2.2.2.2.2.1
  have hFlatM₂_an := hM₂.2.2.2.2.2.2.2.2.2.1
  rcases h3b.1 Λ O₂ M₂.Q_can root₂ (M₂.oldQ_can 0 h0_M₂) g hN ρ E φ ψ
      B₂.data.h_beta B₂.data.h_betaInv B₂.data.betaLeg B₂.data.W_beta M₂.f_can
      hO₂ hQcan₂ hEin hRecO₂ hRecQ₂
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hBetaLeg₂ hWbeta₂_o h0_Wbeta₂
      (fun x hx =>
        let h1 := hMovB₂ x hx; let h2 := hMovM₂ x (hWbeta₂_sub hx)
        ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
         h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
         h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩)
      (fun I z hz => (hFlatM₂_an I z hz).mono hWbeta₂_sub)
      hρ hAdmO₂ hAdmSrc₂ hAdmQ₂ hAdmTgt₂ with
    ⟨δ_sq, hδsq_pos, _, _, hBuildSq⟩
  let δ : ℝ := min δ_aff δ_sq
  refine ⟨δ, lt_min hδaff_pos hδsq_pos, (min_le_left _ _).trans hδaff_le, ?_⟩
  intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 r1 r2 C1_f C2_f
    B₁ M₁ x₂ h_CanRf hBall hAnc1 hAnc2 hfRoot
  have hM₁ := hCan Λ B₁.gE B₁.hgE
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
  rcases hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨h0_M₁, _, hBetaLeg₁, _⟩
  have hBall_aff : ψ (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_aff :=
    Metric.ball_subset_ball (min_le_left _ _) hBall
  have hBall_sq : ψ (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_sq :=
    Metric.ball_subset_ball (min_le_right _ _) hBall
  obtain ⟨hCanBase, hCanPhysical, hTopPhysical, hBotPhysical, hSquareGerm⟩ :=
    hAffNat O₁ root₁ hO₁ ρ f.affHom f.spin hρ le_rfl hfRoot.1 hBall_aff
  have hx₂_W : x₂ ∈ M₂.W_can := (hδaff_W x₂ hBall_aff hfRoot.1.2.2.1).2
  have hx₂_M₂ : B₂.data.h_beta.base (f.affHom.base 0) ∈ M₂.W_can := by
    rw [hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id_eq]
    exact hx₂_W
  exact ⟨h0_M₁, hx₂_M₂, hx₂_W, hCanBase, hCanPhysical,
    hBuildSq O₁ M₁.Q_can root₁ (M₁.oldQ_can 0 h0_M₁) B₁.data.h_beta B₁.data.h_betaInv B₁.data.betaLeg
      f oldO₂_x2 (M₂.oldQ_can (B₂.data.h_beta.base (f.affHom.base 0)) hx₂_M₂) C1_f C2_f h_CanRf
      hO₁ hQcan₁ ⟨B₁.gE, B₁.hgE, hB₁.1⟩
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hBetaLeg₁ hBall_sq hAnc1 hAnc2 hfRoot (congrFun hCanBase 0)
      hCanPhysical hTopPhysical hBotPhysical hSquareGerm⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
