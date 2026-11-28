module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_lapTan_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_bound
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_poisson_bounds_v1.mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (w : ℂ)
    (hw : ‖w‖ ≤ ‖x 1‖) : Function.update x 1 w ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x 1 w ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro i
  by_cases hi : i = 1
  · subst hi
    rw [Function.update_self]
    exact hw.trans_lt ((norm_le_pi_norm x 1).trans_lt hx')
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

/-- `m^m / m! ≤ 4^m`, from `(m/2)^m / m! ≤ exp (m/2) ≤ 2^m`. -/
theorem S_c_1_poisson_bounds_v1.fact_pow (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ 4 ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (x := (m : ℝ) / 2) (by positivity) m
  have h2 : Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by
    rw [← Real.exp_nat_mul, mul_one_div]
  have h3 : Real.exp (1 / 2) < 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
    calc Real.exp (1 / 2) < 1 / (1 - 1 / 2) := h
      _ = 2 := by norm_num
  have h4 : Real.exp (1 / 2) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h3.le m
  have key : (m : ℝ) ^ m / (m.factorial : ℝ) =
      2 ^ m * (((m : ℝ) / 2) ^ m / (m.factorial : ℝ)) := by
    rw [← mul_div_assoc, ← mul_pow, mul_div_cancel₀ (m : ℝ) two_ne_zero]
  have h44 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    norm_num
  rw [key, h44]
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans h4)) (by positivity)

/-- `(2j+1)^{2j} ≤ 4 · 16^j · (2j)!`. -/
theorem S_c_1_poisson_bounds_v1.fact_odd (j : ℕ) :
    (2 * (j : ℝ) + 1) ^ (2 * j) ≤ 4 * 16 ^ j * ((2 * j).factorial : ℝ) := by
  have hA : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have h := S_c_1_poisson_bounds_v1.fact_pow (2 * j + 1)
  have hF1 : (0 : ℝ) < ((2 * j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hF1] at h
  have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by norm_cast
  have hfac : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    norm_cast
  rw [hcast, hfac] at h
  have e1 : (2 * (j : ℝ) + 1) ^ (2 * j) * (2 * (j : ℝ) + 1) = (2 * (j : ℝ) + 1) ^ (2 * j + 1) :=
    (pow_succ _ _).symm
  have e2 : (4 : ℝ) ^ (2 * j + 1) * ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ)) =
      (4 * 16 ^ j * ((2 * j).factorial : ℝ)) * (2 * (j : ℝ) + 1) := by
    rw [pow_succ, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
    ring
  have h' : (2 * (j : ℝ) + 1) ^ (2 * j) * (2 * (j : ℝ) + 1) ≤
      (4 * 16 ^ j * ((2 * j).factorial : ℝ)) * (2 * (j : ℝ) + 1) := by
    rw [e1, ← e2]
    exact h
  exact le_of_mul_le_mul_right h' hA

theorem S_c_1_poisson_bounds_v1.num (M ρ t : ℝ) (j : ℕ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) :
    M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j) /
      ((2 * j).factorial : ℝ) ≤ 4 * M * (1 / 2) ^ j := by
  have hF : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h15 : (0 : ℝ) < 15 * ρ := mul_pos (by norm_num) hρ
  have hBF : (2 * (j : ℝ) + 1) ^ (2 * j) / ((2 * j).factorial : ℝ) ≤ 4 * 16 ^ j :=
    (div_le_iff₀ hF).2 (S_c_1_poisson_bounds_v1.fact_odd j)
  have hu0 : 0 ≤ t / (15 * ρ) := div_nonneg ht0 h15.le
  have hu1 : t / (15 * ρ) ≤ 1 / 15 := by
    rw [div_le_iff₀ h15]
    linarith
  have hq : (t / (15 * ρ)) ^ 2 ≤ 1 / 225 := by
    calc (t / (15 * ρ)) ^ 2 ≤ (1 / 15) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
      _ = 1 / 225 := by norm_num
  have hqj : ((t / (15 * ρ)) ^ 2) ^ j ≤ (1 / 225) ^ j := pow_le_pow_left₀ (sq_nonneg _) hq j
  have hL : M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j) /
      ((2 * j).factorial : ℝ) = M * 2 ^ j * ((2 * (j : ℝ) + 1) ^ (2 * j) /
        ((2 * j).factorial : ℝ)) * ((t / (15 * ρ)) ^ 2) ^ j := by
    rw [← pow_mul, div_pow]
    ring
  have hM2 : 0 ≤ M * 2 ^ j := mul_nonneg hM (by positivity)
  calc M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j) /
        ((2 * j).factorial : ℝ)
      = M * 2 ^ j * ((2 * (j : ℝ) + 1) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          ((t / (15 * ρ)) ^ 2) ^ j := hL
    _ ≤ M * 2 ^ j * (4 * 16 ^ j) * (1 / 225) ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBF hM2) hqj (pow_nonneg (sq_nonneg _) j)
          (mul_nonneg hM2 (by positivity))
    _ = 4 * M * (2 * 16 * (1 / 225)) ^ j := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ 4 * M * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
          (mul_nonneg (by norm_num) hM)

theorem S_c_1_poisson_bounds_v1.numA (M ρ t : ℝ) (j : ℕ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) :
    M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j + 2) /
      ((2 * j + 2).factorial : ℝ) ≤ 4 * M * ρ ^ 2 * (1 / 2) ^ j := by
  have hB := S_c_1_poisson_bounds_v1.num M ρ t j hM hρ ht0 ht
  have hF : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hFG : ((2 * j).factorial : ℝ) ≤ ((2 * j + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show 2 * j ≤ 2 * j + 2 by omega)
  have hK : 0 ≤ M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) :=
    div_nonneg (mul_nonneg (mul_nonneg hM (by positivity)) (by positivity))
      (pow_nonneg (mul_pos (by norm_num) hρ).le _)
  have ht2 : t ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) ≤
      ρ ^ 2 * (t ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    calc t ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)
        ≤ t ^ (2 * j) * ρ ^ 2 / ((2 * j + 2).factorial : ℝ) := by
          rw [pow_add]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (pow_nonneg ht0 _))
            (by positivity)
      _ ≤ t ^ (2 * j) * ρ ^ 2 / ((2 * j).factorial : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ht0 _) (sq_nonneg ρ)) hF hFG
      _ = ρ ^ 2 * (t ^ (2 * j) / ((2 * j).factorial : ℝ)) := by ring
  calc M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j + 2) /
        ((2 * j + 2).factorial : ℝ)
      = (M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j)) *
          (t ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) := by ring
    _ ≤ (M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j)) *
          (ρ ^ 2 * (t ^ (2 * j) / ((2 * j).factorial : ℝ))) := mul_le_mul_of_nonneg_left ht2 hK
    _ = ρ ^ 2 * (M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * ρ) ^ (2 * j) * t ^ (2 * j) /
          ((2 * j).factorial : ℝ)) := by ring
    _ ≤ ρ ^ 2 * (4 * M * (1 / 2) ^ j) := mul_le_mul_of_nonneg_left hB (sq_nonneg ρ)
    _ = 4 * M * ρ ^ 2 * (1 / 2) ^ j := by ring

theorem S_c_1_poisson_bounds_v1 (h₁ : T_c_1_lapTan_bound) (h₂ : T_c_1_I1_bound) :
    T_c_1_poisson_bounds := by
  have hL := h₁
  unfold T_c_1_lapTan_bound at hL
  have hIB := h₂
  unfold T_c_1_I1_bound at hIB
  unfold T_c_1_poisson_bounds
  intro R M g hR hg hgM j x hx
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0 (Metric.mem_ball_self hR))
  have hρ : 0 < R / 16 := div_pos hR (by norm_num)
  have hx' : ‖x‖ < R / 16 := mem_ball_zero_iff.mp hx
  have ht0 : 0 ≤ ‖x 1‖ := norm_nonneg _
  have ht : ‖x 1‖ ≤ R / 16 := (norm_le_pi_norm x 1).trans hx'.le
  have hR15 : R - R / 16 = 15 * (R / 16) := by ring
  have hbd : ∀ w : ℂ, ‖w‖ ≤ ‖x 1‖ → ‖(c1LapTan^[j] g) (Function.update x 1 w)‖ ≤
      M * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (15 * (R / 16)) ^ (2 * j) := by
    intro w hw
    have h := (hL R M g hg hgM).2 j (R / 16) (by linarith) _
      (S_c_1_poisson_bounds_v1.mem _ x hx w hw)
    rwa [hR15] at h
  exact ⟨(hIB (2 * j) _ _ x hbd).trans
      (S_c_1_poisson_bounds_v1.num M (R / 16) ‖x 1‖ j hM hρ ht0 ht),
    (hIB (2 * j + 2) _ _ x hbd).trans
      (S_c_1_poisson_bounds_v1.numA M (R / 16) ‖x 1‖ j hM hρ ht0 ht)⟩

end ProjectiveTwistorEinsteinGerms.Cards
