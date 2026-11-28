module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_identity

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_cech_laurent_split_identity_v1 (hA : T_holo_annulus_cauchy_integral) :
    T_p1p1_cech_laurent_split_identity := by
  intro F r R hr hrR hF ζ hζ1 hζ2
  have hr0 : 0 < r := lt_trans one_pos hr
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  have hRr : R⁻¹ < r⁻¹ := (inv_lt_inv₀ hR0 hr0).mpr hrR
  have hsub : {z : ℂ | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r} ⊆ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} :=
    fun z hz => ⟨lt_of_lt_of_le hRr hz.1, lt_of_le_of_lt hz.2 hrR⟩
  have hcau := hA F r⁻¹ r ζ hrinv hζ1 hζ2 (hF.mono hsub)
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ1
    linarith
  have hcongr : Set.EqOn (fun w : ℂ => ζ⁻¹ * ((1 - w * ζ⁻¹)⁻¹ * F w))
      (fun w : ℂ => -1 * ((w - ζ)⁻¹ * F w)) (Metric.sphere 0 r⁻¹) := by
    intro w _
    show ζ⁻¹ * ((1 - w * ζ⁻¹)⁻¹ * F w) = -1 * ((w - ζ)⁻¹ * F w)
    have e1 : 1 - w * ζ⁻¹ = (ζ - w) * ζ⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hζ0]
    have e2 : (ζ - w)⁻¹ = -(w - ζ)⁻¹ := by
      rw [← neg_sub w ζ, inv_neg]
    rw [e1, mul_inv, inv_inv, e2]
    have e3 : ζ⁻¹ * (-(w - ζ)⁻¹ * ζ * F w) = (ζ⁻¹ * ζ) * (-1 * ((w - ζ)⁻¹ * F w)) := by
      ring
    rw [e3, inv_mul_cancel₀ hζ0, one_mul]
  have hI : circleIntegral (fun w : ℂ => ζ⁻¹ * ((1 - w * ζ⁻¹)⁻¹ * F w)) 0 r⁻¹ =
      circleIntegral (fun w : ℂ => -1 * ((w - ζ)⁻¹ * F w)) 0 r⁻¹ :=
    circleIntegral.integral_congr (le_of_lt hrinv) hcongr
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul] at hI
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : (2 * Real.pi * Complex.I : ℂ)⁻¹ * (2 * Real.pi * Complex.I) = 1 :=
    inv_mul_cancel₀ h2pi
  unfold p1LaurentSouth p1LaurentNorth
  linear_combination (-(2 * Real.pi * Complex.I : ℂ)⁻¹) * hcau - F ζ * hc -
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * hI

end ProjectiveTwistorEinsteinGerms.Cards
