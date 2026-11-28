module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_amp_coeff_circle_v1 : T_6_jet_amp_coeff_circle := by
  intro f R hR hf n
  have hc := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  simp only [sub_zero, one_div, smul_eq_mul] at hc
  symm
  calc
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        circleIntegral (fun z => (z ^ (n + 1))⁻¹ * f z) 0 R := by
      rw [← circleIntegral.integral_const_mul]
      congr 1
      funext z
      exact mul_assoc _ _ _
    _ = ampTaylorCoeff f n := by
      rw [hc, ampTaylorCoeff, smul_eq_mul, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards
