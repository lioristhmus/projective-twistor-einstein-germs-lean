module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_forward_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_inverse_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(r+1)(r+2)(r+3)(r+4) ≤ (2^{r+4})⁴`. -/
theorem S_5_derived_dual_exp_transfer_v1.poly_le (r : ℕ) :
    ((r : ℝ) + 1) * (r + 2) * (r + 3) * (r + 4) ≤ ((2 : ℝ) ^ (r + 4)) ^ 4 := by
  have hlt : r + 4 < 2 ^ (r + 4) := (r + 4).lt_two_pow_self
  have h1 : r + 1 ≤ 2 ^ (r + 4) := (show r + 1 ≤ r + 4 by omega).trans hlt.le
  have h2 : r + 2 ≤ 2 ^ (r + 4) := (show r + 2 ≤ r + 4 by omega).trans hlt.le
  have h3 : r + 3 ≤ 2 ^ (r + 4) := (show r + 3 ≤ r + 4 by omega).trans hlt.le
  have hN : (r + 1) * (r + 2) * (r + 3) * (r + 4) ≤ (2 ^ (r + 4)) ^ 4 := by
    calc (r + 1) * (r + 2) * (r + 3) * (r + 4)
        ≤ 2 ^ (r + 4) * 2 ^ (r + 4) * 2 ^ (r + 4) * 2 ^ (r + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hlt.le
      _ = (2 ^ (r + 4)) ^ 4 := by ring
  exact_mod_cast hN

theorem S_5_derived_dual_exp_transfer_v1 (hf : T_5_derived_dual_forward_bound)
    (hi : T_5_derived_dual_inverse_bound) : T_5_derived_dual_exp_transfer := by
  have hf' := hf
  have hi' := hi
  unfold T_5_derived_dual_forward_bound at hf'
  unfold T_5_derived_dual_inverse_bound at hi'
  unfold T_5_derived_dual_exp_transfer
  refine ⟨fun c A B hB hc hcb => ?_, fun d A B hB hd hdb => ?_⟩
  · have hA : 0 ≤ A := by
      have h0 := hcb 0 0 0
      rw [pow_zero, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hm1 : 1 ≤ max B 1 := le_max_right B 1
    have h2m : 0 ≤ 2 * max B 1 := by linarith
    intro n j a
    by_cases h4 : 4 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      by_cases hs : a ≤ r ∧ j ≤ r + 4
      · have hBm : B ^ r ≤ max B 1 ^ (r + 4) :=
          (pow_le_pow_left₀ hB.le (le_max_left B 1) r).trans
            (pow_le_pow_right₀ hm1 (Nat.le_add_right r 4))
        calc ‖derivedDualArray c (r + 4) j a‖ ≤ (2 : ℝ) ^ (r + 4) * ‖c r a j‖ :=
              hf' c r a j hs.1 hs.2
          _ ≤ 2 ^ (r + 4) * (A * max B 1 ^ (r + 4)) :=
              mul_le_mul_of_nonneg_left ((hcb r a j).trans (mul_le_mul_of_nonneg_left hBm hA))
                (by positivity)
          _ = A * (2 * max B 1) ^ (r + 4) := by
              rw [mul_pow]
              ring
      · have h0 : c r a j = 0 := hc r a j (by
          intro h
          have h' : a ≤ r ∧ (j : ℤ) ≤ (r : ℤ) - (-6) - 2 := h
          omega)
        have hz : derivedDualArray c (r + 4) j a = 0 := by
          unfold derivedDualArray
          rw [ite_eq_left h4, Nat.add_sub_cancel, h0, mul_zero]
        rw [hz, norm_zero]
        exact mul_nonneg hA (pow_nonneg h2m _)
    · have hz : derivedDualArray c n j a = 0 := by
        unfold derivedDualArray
        exact ite_eq_right h4
      rw [hz, norm_zero]
      exact mul_nonneg hA (pow_nonneg h2m _)
  · have hA : 0 ≤ A := by
      have h0 := hdb 0 0 0
      rw [pow_zero, mul_one] at h0
      exact (norm_nonneg _).trans h0
    intro r a j
    by_cases hs : a ≤ r ∧ j ≤ r + 4
    · have hP := S_5_derived_dual_exp_transfer_v1.poly_le r
      calc ‖derivedDualInverseArray d r a j‖
          ≤ ((r + 1) * (r + 2) * (r + 3) * (r + 4) * 2 ^ r : ℝ) * ‖d (r + 4) j a‖ :=
            hi' d r a j hs.1 hs.2
        _ ≤ ((2 : ℝ) ^ (r + 4)) ^ 4 * 2 ^ r * (A * B ^ (r + 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP (by positivity)) (hdb (r + 4) j a)
              (norm_nonneg _) (by positivity)
        _ = 2 ^ 16 * A * B ^ 4 * (2 ^ 5 * B) ^ r := by
            rw [mul_pow]
            simp only [← pow_mul]
            ring
    · have h0 : d (r + 4) j a = 0 := hd (r + 4) j a (by
        intro h
        have h' : j ≤ r + 4 ∧ (a : ℤ) ≤ ((r + 4 : ℕ) : ℤ) - 2 - 2 := h
        omega)
      have hz : derivedDualInverseArray d r a j = 0 := by
        unfold derivedDualInverseArray
        rw [h0, mul_zero]
      rw [hz, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (pow_nonneg hB.le 4))
        (pow_nonneg (mul_nonneg (by norm_num) hB.le) r)

end ProjectiveTwistorEinsteinGerms.Cards
