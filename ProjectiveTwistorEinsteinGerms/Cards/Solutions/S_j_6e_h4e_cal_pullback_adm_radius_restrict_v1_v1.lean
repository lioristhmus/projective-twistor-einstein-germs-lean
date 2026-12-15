module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

theorem S_j_6e_h4e_cal_pullback_adm_radius_restrict_v1_v1 :
    T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1 := by
  intro Λ ι C g hN ρ ρ' E φ ψ hAdm hρ' hle
  obtain ⟨hChart, hPb⟩ := hAdm
  obtain ⟨hN_ein, hE, hφAn, hφ0, hφD, hψAn, hψ0, hψD, hψφ, hφψ, hBall⟩ := hChart
  refine ⟨⟨⟨hρ', hN_ein.2.1, fun x hx => hN_ein.2.2 x (Metric.ball_subset_ball hle hx)⟩,
    ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hle hx)⟩,
    hφAn, hφ0, hφD, hψAn, hψ0, hψD, hψφ, hφψ,
    fun x hx => hBall x (Metric.ball_subset_ball hle hx)⟩, ?_⟩
  intro F A hAn hB hInv hD
  exact hPb F A hAn (Metric.ball_subset_ball hle hB) hInv hD

end ProjectiveTwistorEinsteinGerms.Cards

end
