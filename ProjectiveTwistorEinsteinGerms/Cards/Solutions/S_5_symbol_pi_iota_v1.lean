module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_pi_iota
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_3_radial_vacuum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_curv_poly_jet

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_pi_iota_v1 (h₁ : T_c_3_radial_vacuum) (h₂ : T_5_symbol_curv_poly_jet) :
    T_5_symbol_pi_iota := by
  intro m _ U
  obtain ⟨hR, hRic, htr⟩ := h₁ (m - 2) U
  have hS0 : d5Schouten (d5RadialMetric (m - 2) U) = 0 := by
    rw [show d5Schouten = (1 / 2 : ℂ) • (d5LinRicci - (1 / 6 : ℂ) •
      (d5EtaMul ∘ₗ d5Trace ∘ₗ d5LinRicci)) from rfl]
    simp [hRic]
  have hW : d5LinWeyl (d5RadialMetric (m - 2) U) = d5LinRiemann (d5RadialMetric (m - 2) U) := by
    rw [show d5LinWeyl = d5LinRiemann - d5KN ∘ₗ d5Schouten from rfl, LinearMap.sub_apply,
      LinearMap.comp_apply, hS0, map_zero, sub_zero]
  have hTF : d5TF (d5RadialMetric (m - 2) U) = d5RadialMetric (m - 2) U := by
    show d5RadialMetric (m - 2) U -
      (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5RadialMetric (m - 2) U)) = _
    rw [htr, map_zero, smul_zero, sub_zero]
  have hJ : d5RecordJet (m - 2) (d5RadialMetric (m - 2) U) =
      HighestCurvature.ofInputs U.1 U.2 := by
    funext w a b c d
    show MvPolynomial.constantCoeff
      (d5IterPD (List.ofFn w) (d5LinWeyl (d5RadialMetric (m - 2) U) a b c d)) = _
    rw [hW, hR]
    exact h₂ (m - 2) _
      (fun σ v => (HighestCurvature.ofInputs_compatible U.1 U.2).derivative_perm σ v) w a b c d
  unfold d5RecordFun Paper.averagedProjection
  rw [hTF, hJ, TensorCurvature.components_tensor, HighestCurvature.plusInput_ofInputs,
    HighestCurvature.minusInput_ofInputs]

end ProjectiveTwistorEinsteinGerms.Cards
