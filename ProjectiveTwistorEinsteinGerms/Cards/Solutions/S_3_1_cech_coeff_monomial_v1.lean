module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_monomial

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `∮_{|z| = R} z^k dz` is `2πi` for `k = -1` and `0` otherwise. -/
theorem S_3_1_cech_coeff_monomial_v1.circ_zpow (R : ℝ) (hR : R ≠ 0) (k : ℤ) :
    circleIntegral (fun z : ℂ => z ^ k) 0 R =
      if k = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  by_cases hk : k = -1
  · subst hk
    rw [ite_eq_left (rfl : (-1 : ℤ) = -1)]
    have h := circleIntegral.integral_sub_center_inv (0 : ℂ) hR
    simp only [sub_zero] at h
    simp only [zpow_neg_one]
    exact h
  · rw [ite_eq_right hk]
    have h := circleIntegral.integral_sub_zpow_of_ne hk (0 : ℂ) 0 R
    simp only [sub_zero] at h
    exact h

/-- If `f x = c * x ^ k` away from `0`, then `∮_{|x| = R} f = c * [k = -1] * 2πi`. -/
theorem S_3_1_cech_coeff_monomial_v1.circ_const_zpow (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ)
    (c : ℂ) (k : ℤ) (hf : ∀ x : ℂ, x ≠ 0 → f x = c * x ^ k) :
    circleIntegral f 0 R = c * (if k = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) := by
  have hc : circleIntegral f 0 R = circleIntegral (fun x : ℂ => c * x ^ k) 0 R :=
    circleIntegral.integral_congr hR.le (fun x hx => hf x (Metric.ne_of_mem_sphere hx hR.ne'))
  rw [hc, circleIntegral.integral_const_mul, S_3_1_cech_coeff_monomial_v1.circ_zpow R hR.ne' k]

/-- The integrand of the coefficient functional on a monomial, away from the axes. -/
theorem S_3_1_cech_coeff_monomial_v1.integrand (n a n' a' : ℕ) (h h' : ℤ) (w0 w1 z : ℂ)
    (h0 : w0 ≠ 0) (h1 : w1 ≠ 0) (hz : z ≠ 0) :
    w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
        (cechFiberMonomial n' a' (![w0, w1], z).1 * (![w0, w1], z).2 ^ h') =
      w1 ^ (-(a : ℤ) - 1 + (a' : ℤ)) * z ^ (-h - 1 + h') *
        w0 ^ (-((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ)) := by
  have e : cechFiberMonomial n' a' (![w0, w1], z).1 * (![w0, w1], z).2 ^ h' =
      w0 ^ (n' - a') * w1 ^ a' * z ^ h' := rfl
  rw [e, zpow_add₀ h0, zpow_add₀ h1, zpow_add₀ hz, zpow_natCast, zpow_natCast]
  ring

theorem S_3_1_cech_coeff_monomial_v1 : T_3_1_cech_coeff_monomial := by
  unfold T_3_1_cech_coeff_monomial
  intro r s hr hs n a h n' a' h' han han'
  have inner : ∀ w1 z : ℂ, w1 ≠ 0 → z ≠ 0 →
      circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
            (cechFiberMonomial n' a' (![w0, w1], z).1 * (![w0, w1], z).2 ^ h')) 0 r =
        w1 ^ (-(a : ℤ) - 1 + (a' : ℤ)) * z ^ (-h - 1 + h') *
          (if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I else 0) := by
    intro w1 z h1 hz
    exact S_3_1_cech_coeff_monomial_v1.circ_const_zpow r hr _
      (w1 ^ (-(a : ℤ) - 1 + (a' : ℤ)) * z ^ (-h - 1 + h'))
      (-((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ))
      (fun w0 h0 => S_3_1_cech_coeff_monomial_v1.integrand n a n' a' h h' w0 w1 z h0 h1 hz)
  have middle : ∀ z : ℂ, z ≠ 0 →
      circleIntegral (fun w1 : ℂ =>
        circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
            (cechFiberMonomial n' a' (![w0, w1], z).1 * (![w0, w1], z).2 ^ h')) 0 r) 0 r =
        z ^ (-h - 1 + h') *
          (if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -(a : ℤ) - 1 + (a' : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) := by
    intro z hz
    exact S_3_1_cech_coeff_monomial_v1.circ_const_zpow r hr _
      (z ^ (-h - 1 + h') *
        (if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
          2 * (Real.pi : ℂ) * Complex.I else 0))
      (-(a : ℤ) - 1 + (a' : ℤ))
      (fun w1 h1 => (inner w1 z h1 hz).trans (by ring))
  have outer :
      circleIntegral (fun z : ℂ =>
        circleIntegral (fun w1 : ℂ =>
          circleIntegral (fun w0 : ℂ =>
            w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
              (cechFiberMonomial n' a' (![w0, w1], z).1 * (![w0, w1], z).2 ^ h')) 0 r) 0 r) 0 s =
        (if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -(a : ℤ) - 1 + (a' : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -h - 1 + h' = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) :=
    S_3_1_cech_coeff_monomial_v1.circ_const_zpow s hs _
      ((if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
          2 * (Real.pi : ℂ) * Complex.I else 0) *
        (if -(a : ℤ) - 1 + (a' : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0))
      (-h - 1 + h')
      (fun z hz => (middle z hz).trans (by ring))
  have key : cechCoeff r s n a h (fun p => cechFiberMonomial n' a' p.1 * p.2 ^ h') =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 3 *
        ((if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -(a : ℤ) - 1 + (a' : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -h - 1 + h' = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0)) := by
    rw [← outer]
    rfl
  rw [key]
  by_cases hc : n = n' ∧ a = a' ∧ h = h'
  · have e0 : -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 := by omega
    have e1 : -(a : ℤ) - 1 + (a' : ℤ) = -1 := by omega
    have e2 : -h - 1 + h' = -1 := by omega
    rw [ite_eq_left e0, ite_eq_left e1, ite_eq_left e2, ite_eq_left hc, inv_pow, ← pow_three']
    exact inv_mul_cancel₀ (pow_ne_zero 3 Complex.two_pi_I_ne_zero)
  · have hprod :
        (if -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1 then
            2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -(a : ℤ) - 1 + (a' : ℤ) = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) *
          (if -h - 1 + h' = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0) = 0 := by
      by_cases e0 : -((n - a : ℕ) : ℤ) - 1 + ((n' - a' : ℕ) : ℤ) = -1
      · by_cases e1 : -(a : ℤ) - 1 + (a' : ℤ) = -1
        · have e2 : ¬ (-h - 1 + h' = -1) := by omega
          rw [ite_eq_right e2, mul_zero]
        · rw [ite_eq_right e1, mul_zero, zero_mul]
      · rw [ite_eq_right e0, zero_mul, zero_mul]
    rw [ite_eq_right hc, hprod, mul_zero]

end ProjectiveTwistorEinsteinGerms.Cards
