module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_paired_aff_central_b2_v1

/-!
# Proof of S3.1: Normal Einstein Metric Family & Derived Holomorphic Paired Calibrated-Affine Comparisons
(`S_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1_v1`)

Thin assembly wrapper combining closed `T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1` (`s3-1a`)
and `T_h_4c2d_lorentz_paired_aff_central_b2_v1` (`s3-1b2b1b`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

theorem S_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1_v1
    (hS31a : T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1)
    (hAffLoc : T_h_4c2d_lorentz_paired_aff_central_b2_v1) :
    T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1 := by
  refine ⟨hS31a.1, ?_, hS31a.2.2⟩
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ hPair hRelHaus
  obtain ⟨P_open, f₁, Ω_cov, r_G, ρ_N, B_N, G, gN, φ_exp, ψ_exp,
    _, _, _, hRelSky, hΩrG_sub,
    hS1_open, hCore_S1, hFlat, hFlat_match,
    hΩ_open, hK_sub, hΩ_sub, hΩ_comp, hΩ_sym,
    hrG_pos, hρN_pos, hBN_pos, hL_an, hG_an, hG_sym, hG_pt,
    hgN_an, hgN_bd, hφ_an, hψ_an, hφ_maps, hPt⟩ :=
    hS31a.2.1 F K_sym Ω₀ hPair
  have hΩ_sub_param : Ω_cov ⊆ F.param := hΩ_sub.trans hPair.2.2.2.2.2.2.1
  have hIndOp : ∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) :=
    fun p hp => F.base.fibre p (F.param_subset (hΩ_sub_param hp))
  have hL_conj : ∀ p ∈ Ω_cov, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
    fun p hp => (hPair.2.2.2.2.2.2.2.2 p (hΩ_sub hp)).1
  have h2c := hAffLoc F.param Ω_cov P_open L O r_G ρ_N B_N G gN φ_exp ψ_exp
    F.param_open hΩ_open hΩ_sub_param hΩ_sym hRelSky hΩrG_sub hIndOp hL_conj
    hrG_pos hρN_pos hBN_pos hG_an hG_sym hgN_an hgN_bd hφ_an hψ_an hφ_maps
    (fun p hp =>
      let hg := hG_pt p hp
      let hpt := hPt p hp
      ⟨hg.2.1, hpt.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1,
       hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.1,
       hpt.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2⟩)
  have h2cCore (p₀ : H1PassiveParameterV1 k) (hp₀ : p₀ ∈ K_sym) :=
    h2c p₀ (hK_sub hp₀) (fun p hPairPoint i j y z hy hz ⟨ps, ys, hOld, hps, hys, hzs⟩ =>
      hRelHaus p₀ hp₀ p hPairPoint i j y z hy hz
        ⟨ps, ys, fun n => ⟨hΩ_sub (hOld n).1, (hOld n).2⟩, hps, hys, hzs⟩)
  exact ⟨f₁, Ω_cov, r_G, ρ_N, B_N, G, gN, φ_exp, ψ_exp,
    hS1_open, hCore_S1, hFlat, hFlat_match,
    hΩ_open, hK_sub, hΩ_sub, hΩ_comp, hΩ_sym,
    hrG_pos, hρN_pos, hBN_pos, hL_an, hG_an, hG_sym, hG_pt,
    hgN_an, hgN_bd, hφ_an, hψ_an, hPt, h2cCore⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
