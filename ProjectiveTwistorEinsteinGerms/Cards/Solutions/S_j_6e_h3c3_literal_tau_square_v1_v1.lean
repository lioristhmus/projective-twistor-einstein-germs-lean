module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_literal_tau_postcomp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_literal_tau_square_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c3_literal_tau_radius {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C D ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C D δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

theorem S_j_6e_h3c3_literal_tau_square_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hPost : T_j_6e_h3c3_literal_tau_postcomp_v1) :
    T_j_6e_h3c3_literal_tau_square_v1 := by
  intro Λ ι12 ι22 κT _ Q12 Q22 τ2 ST gT hN ρ ρRay E φ ψ
    hQ12 hQ22 hτ2 hτB2 hρ hAdm12 hAdm22 hRayT hRecRayT hRayAdm
  obtain ⟨W, hW, h0, hComp⟩ :=
    hPost Q12 Q22 τ2 gT hN ρ E φ ψ hQ12 hQ22 hτ2 hτB2 hAdm12 hAdm22
  have hRec22 := h3b2.2.2.1 hρ hAdm22
  obtain ⟨ρT, hρT, _, _, hEquiv22, _⟩ :=
    h57.2.1.2 Λ ι22 κT (inferInstance : Fintype κT) Q22 ST gT
      hQ22 hRec22 hRayT hRecRayT hN ρRay E φ ψ hRayAdm
  have hPre : φ ⁻¹' W ∈ 𝓝 (0 : Point) :=
    hAdm22.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm22.1.2.2.2.1]; exact hW.mem_nhds h0)
  obtain ⟨ρW, hρW, hBallW⟩ := Metric.mem_nhds_iff.mp hPre
  let δ := min ρ (min ρT ρW)
  have hδ : 0 < δ := lt_min hρ (lt_min hρT hρW)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδT : δ ≤ ρT := (min_le_right _ _).trans (min_le_left _ _)
  have hδW : δ ≤ ρW := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδρ, ?_⟩
  intro ι11 ι21 κS _ Q11 Q21 τ1 SS gS hQ11 hQ21 hτ1 hτB1 hRec11 hRayS hRecRayS
    h1 h2 F s ρ₁ hB1 hB2 hBall hP1 hP2
  have hXW : h1.base 0 ∈ W := by
    rw [← hP1.2.2.1, hB1]
    exact hBallW (Metric.ball_subset_ball hδW hBall)
  have hP1ρ := h3c3_literal_tau_radius
    (show ψ (h1.base 0) ∈ Metric.ball (0 : Point) ρ from by rw [hB1]; exact Metric.ball_subset_ball hδρ hBall)
    hP1
  have hTop := hComp hQ11 le_rfl hP1ρ hXW
  have hBot := h3a1.1.2 hQ11 hQ21 hτ1 hτB1 hAdm22 le_rfl hP2
  have hTopB := hTop.1.trans hB1
  have hBotB := hBot.1.trans hB2
  refine ⟨hTopB, hBotB, hTop.2, hBot.2, ?_⟩
  exact (hEquiv22 ι11 κS (inferInstance : Fintype κS) Q11 SS gS
      hQ11 hRec11 hRayS hRecRayS δ hδ hδT).2.1 _ _ s s
    (h3c3_literal_tau_radius (by rw [hTopB]; exact hBall) hTop.2)
    (h3c3_literal_tau_radius (by rw [hBotB]; exact hBall) hBot.2)
    (Filter.EventuallyEq.of_eq (hTopB.trans hBotB.symm)) rfl

end ProjectiveTwistorEinsteinGerms.Cards
end
