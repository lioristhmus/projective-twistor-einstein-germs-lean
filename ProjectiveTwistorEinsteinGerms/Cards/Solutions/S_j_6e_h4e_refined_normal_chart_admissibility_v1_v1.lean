module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refined_normal_chart_admissibility_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

private lemma h4e_norm_chart_shrink {Λ : ℂ} {g hN : MetricField} {ρ₁ ρ₂ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hC : IsCanonicalNormalChartOf Λ g hN ρ₂ E φ ψ) (hpos : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) :
    IsCanonicalNormalChartOf Λ g hN ρ₁ E φ ψ :=
  ⟨⟨hpos, hC.1.2.1, fun x hx => hC.1.2.2 x (Metric.ball_subset_ball hle hx)⟩,
   ⟨hC.2.1.1, fun x hx => hC.2.1.2 x (Metric.ball_subset_ball hle hx)⟩,
   hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1,
   hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
   fun x hx => hC.2.2.2.2.2.2.2.2.2.2 x (Metric.ball_subset_ball hle hx)⟩

theorem S_j_6e_h4e_refined_normal_chart_admissibility_v1_v1
    (h83 : T_8_3_ray_affine_pullback_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hRec : T_j_6e_h3b2_moving_ref_germ_helpers_v1) :
    T_j_6e_h4e_refined_normal_chart_admissibility_v1 := by
  intro Λ ι κ g M O R h_from hM hO hR hRecO hCmp hId
  have hCore := hM.2.2.1
  have hAdm := hM.2.2.2.2.2.1
  have hCO : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCR : IsCalibratedAffineObject Λ (opToCalibratedAffine R) :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRecR := hRec.2.1 hCR hCO hRecO hCmp hId
  obtain ⟨ρS, _, hSle, hRay⟩ := h83.1 Λ M.κ_can M.fintype_can M.S_can hCore.1
    M.g_can hCore.2.1 M.hN_can M.ρ_can M.E_can M.φ_can M.ψ_can hAdm.1
  obtain ⟨ρO, hOpos, hOle, hOAdm, _, _⟩ := h57.2.1.2 Λ ι M.κ_can M.fintype_can
    (opToCalibratedAffine O) M.S_can M.g_can hCO hRecO hCore.1 hCore.2.1
    M.hN_can ρS M.E_can M.φ_can M.ψ_can hRay
  obtain ⟨ρR, hRpos, _, hRAdm, _, _⟩ := h57.2.1.2 Λ κ M.κ_can M.fintype_can
    (opToCalibratedAffine R) M.S_can M.g_can hCR hRecR hCore.1 hCore.2.1
    M.hN_can ρS M.E_can M.φ_can M.ψ_can hRay
  have hp : 0 < min ρO ρR := lt_min hOpos hRpos
  have hle : min ρO ρR ≤ M.ρ_can := (min_le_left ρO ρR).trans (hOle.trans hSle)
  have hN := h4e_norm_chart_shrink hAdm.1 hp hle
  exact ⟨min ρO ρR, hp, hle, hRecR,
    ⟨hN, fun F A hF hb hφ hD => hOAdm F A hF (Metric.ball_subset_ball (min_le_left _ _) hb) hφ hD⟩,
    ⟨hN, fun F A hF hb hφ hD => hRAdm F A hF (Metric.ball_subset_ball (min_le_right _ _) hb) hφ hD⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
