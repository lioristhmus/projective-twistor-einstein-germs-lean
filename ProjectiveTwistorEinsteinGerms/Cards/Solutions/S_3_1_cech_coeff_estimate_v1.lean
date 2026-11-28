module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_estimate

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Pointwise bound of the integrand on the torus. -/
theorem S_3_1_cech_coeff_estimate_v1.pt (F : CechPt → ℂ) (r s M : ℝ) (hr : 0 < r)
    (hs : 0 < s)
    (hF : ∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = s → ‖F (![w0, w1], z)‖ ≤ M)
    (n a : ℕ) (h : ℤ) (w0 w1 z : ℂ) (h0 : ‖w0‖ = r) (h1 : ‖w1‖ = r) (hz : ‖z‖ = s) :
    ‖w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
        F (![w0, w1], z)‖ ≤
      r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * s ^ (-h - 1) * M := by
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, h0, h1, hz]
  exact mul_le_mul_of_nonneg_left (hF w0 w1 z h0 h1 hz)
    (mul_pos (mul_pos (zpow_pos hr _) (zpow_pos hr _)) (zpow_pos hs _)).le

theorem S_3_1_cech_coeff_estimate_v1 : T_3_1_cech_coeff_estimate := by
  unfold T_3_1_cech_coeff_estimate
  intro F r s M hr hs hF n a h han
  have inner : ∀ w1 z : ℂ, ‖w1‖ = r → ‖z‖ = s →
      ‖circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
            F (![w0, w1], z)) 0 r‖ ≤
        2 * Real.pi * r *
          (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * s ^ (-h - 1) * M) :=
    fun w1 z h1 hz => circleIntegral.norm_integral_le_of_norm_le_const hr.le
      (fun w0 hw0 => S_3_1_cech_coeff_estimate_v1.pt F r s M hr hs hF n a h w0 w1 z
        (mem_sphere_zero_iff_norm.mp hw0) h1 hz)
  have middle : ∀ z : ℂ, ‖z‖ = s →
      ‖circleIntegral (fun w1 : ℂ =>
        circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
            F (![w0, w1], z)) 0 r) 0 r‖ ≤
        2 * Real.pi * r * (2 * Real.pi * r *
          (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * s ^ (-h - 1) * M)) :=
    fun z hz => circleIntegral.norm_integral_le_of_norm_le_const hr.le
      (fun w1 hw1 => inner w1 z (mem_sphere_zero_iff_norm.mp hw1) hz)
  have outer :
      ‖circleIntegral (fun z : ℂ =>
        circleIntegral (fun w1 : ℂ =>
          circleIntegral (fun w0 : ℂ =>
            w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
              F (![w0, w1], z)) 0 r) 0 r) 0 s‖ ≤
        2 * Real.pi * s * (2 * Real.pi * r * (2 * Real.pi * r *
          (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * s ^ (-h - 1) * M))) :=
    circleIntegral.norm_integral_le_of_norm_le_const hs.le
      (fun z hz => middle z (mem_sphere_zero_iff_norm.mp hz))
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have er : r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * (r * r) = r ^ (-(n : ℤ)) := by
    rw [← zpow_two, ← zpow_add₀ hr0, ← zpow_add₀ hr0]
    congr 1
    omega
  have es : s ^ (-h - 1) * s = s ^ (-h) := by
    rw [← zpow_add_one₀ hs0]
    congr 1
    omega
  have hpi : (2 * Real.pi)⁻¹ ^ 3 * (2 * Real.pi) ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity), one_pow]
  have hc : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 3‖ = (2 * Real.pi)⁻¹ ^ 3 := by
    rw [norm_pow, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
      Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
  unfold cechCoeff
  rw [norm_mul, hc]
  calc (2 * Real.pi)⁻¹ ^ 3 *
        ‖circleIntegral (fun z : ℂ =>
          circleIntegral (fun w1 : ℂ =>
            circleIntegral (fun w0 : ℂ =>
              w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
                F (![w0, w1], z)) 0 r) 0 r) 0 s‖
      ≤ (2 * Real.pi)⁻¹ ^ 3 * (2 * Real.pi * s * (2 * Real.pi * r * (2 * Real.pi * r *
          (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * s ^ (-h - 1) * M)))) :=
        mul_le_mul_of_nonneg_left outer (by positivity)
    _ = ((2 * Real.pi)⁻¹ ^ 3 * (2 * Real.pi) ^ 3) *
          (M * (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) * (r * r)) *
            (s ^ (-h - 1) * s)) := by ring
    _ = M * r ^ (-(n : ℤ)) * s ^ (-h) := by rw [hpi, one_mul, er, es]

end ProjectiveTwistorEinsteinGerms.Cards
