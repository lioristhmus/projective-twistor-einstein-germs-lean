module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_actual_beta_square_in_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_original_target_radii_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_two_actual_beta_squares_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_j_6e_h3c_two_actual_beta_squares_v1_v1
    (hOne : T_j_6e_h3c_actual_beta_square_in_chart_v1)
    (hRadii : T_j_6e_h3c_original_target_radii_v1) :
    T_j_6e_h3c_two_actual_beta_squares_v1 := by
  intro Can1 Can2 β1 β2 hCan1 hCan2 hβ1 hβ2 Λ ι₂ α₂ _ _ O₂ root₂ hO₂
    B12 B22 M12 M22 hTau2 hTauInv2 L2 hTauValid
  have hM12 := hCan1 Λ B12.gE B12.hgE
  have hM22 := hCan2 Λ B22.gE B22.hgE
  have hB12 := hβ1 Λ O₂ root₂ hO₂
  have hB22 := hβ2 Λ O₂ root₂ hO₂
  obtain ⟨rView, rTr, hρTr, hTrView, hView1,
    hAdm12, hAdmLS, hAdm22, hAdmLT, hAdmO₂, hAdmBS, hAdmBT⟩ :=
    hRadii Can1 Can2 β1 β2 Λ O₂ root₂ hO₂ hM12 hM22 hB12 hB22 hTau2 hTauInv2 L2 hTauValid
  have hB12tail :=
    hB12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨δ₁, hδ₁, _, hDo1⟩ :=
    hOne Can1 β1 hCan1 hβ1 Λ O₂ root₂ hO₂ B12.gE M12.hN_can B12.data.ρ_O
      M12.E_can M12.φ_can M12.ψ_can B12.hgE hB12tail.2.2.2.2.2.1
      hB12tail.2.2.2.2.2.2.2.1 hB12tail.2.2.2.2.2.2.2.2.1
      hB12tail.2.2.2.2.2.2.2.2.2.1 hB12tail.2.2.2.2.2.2.2.2.2.2
  obtain ⟨δ₂, hδ₂, hδ₂Tr, hDo2⟩ :=
    hOne Can2 β2 hCan2 hβ2 Λ O₂ root₂ hO₂ M12.g_can M12.hN_can rTr
      M12.E_can M12.φ_can M12.ψ_can hM12.2.1 hρTr hAdmO₂ hAdmBS hAdm22 hAdmBT
  let δ := min δ₁ δ₂
  have hδLe₁ : δ ≤ δ₁ := min_le_left _ _
  have hδLe₂ : δ ≤ δ₂ := min_le_right _ _
  have hδTr : δ ≤ rTr := hδLe₂.trans hδ₂Tr
  refine ⟨rView, rTr, δ, lt_min hδ₁ hδ₂, hδTr, hρTr, hTrView, hView1,
    hAdm12, hAdmLS, hAdm22, hAdmLT, hAdmO₂, hAdmBS, hAdmBT, ?_⟩
  intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 r1 r2 C1 C2
  dsimp only
  intro hBall hAnc1 hAnc2 hfRoot
  have hBallTr : M12.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) rTr :=
    Metric.ball_subset_ball hδTr hBall
  have hfRootTr : IsRootedOpPhysicalComparisonV1 O₁ O₂ rTr M12.E_can M12.φ_can M12.ψ_can f C1 C2 :=
    ⟨⟨hfRoot.1.1, hBallTr, hfRoot.1.2.2⟩, hfRoot.2⟩
  obtain ⟨h011, hy12, hx12, hBase1, hPhys1, hSq1⟩ :=
    hDo1 O₁ root₁ hO₁ f oldO₂_x2 C1 C2
      (Metric.ball_subset_ball hδLe₁ hBall) hAnc1 hAnc2 hfRoot
  obtain ⟨h021, hy22, hx22, hBase2, hPhys2, hSq2⟩ :=
    hDo2 O₁ root₁ hO₁ f oldO₂_x2 C1 C2
      (Metric.ball_subset_ball hδLe₂ hBall) hAnc1 hAnc2 hfRootTr
  exact ⟨h011, h021, hy12, hy22, hx12, hx22, hBase1, hBase2, hPhys1, hPhys2, hSq1, hSq2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
