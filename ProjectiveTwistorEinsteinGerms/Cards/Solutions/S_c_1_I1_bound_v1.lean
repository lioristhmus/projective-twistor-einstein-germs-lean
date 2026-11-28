module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_bound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_I1_bound_v1.int_pow (n : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ n = 1 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (s ^ n) s := by
    intro s _
    have h := (hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hn] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow n).intervalIntegrable 0 1)]
  simp

theorem S_c_1_I1_bound_v1 : T_c_1_I1_bound := by
  unfold T_c_1_I1_bound
  intro n
  induction n with
  | zero =>
    intro h N x hb
    have h0 := hb (x 1) le_rfl
    rw [Function.update_eq_self] at h0
    simpa using h0
  | succ n ih =>
    intro h N x hb
    rw [Function.iterate_succ_apply']
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖x 1 * (c1I1^[n] h) (Function.update x 1 ((s : ℂ) * x 1))‖ ≤
          ‖x 1‖ * (N * (s * ‖x 1‖) ^ n / (n.factorial : ℝ)) := by
      intro s hs
      have hsn : ‖(s : ℂ) * x 1‖ = s * ‖x 1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      have hle : s * ‖x 1‖ ≤ ‖x 1‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
      have key := ih h N (Function.update x 1 ((s : ℂ) * x 1)) (fun w hw => by
        rw [Function.update_idem]
        rw [Function.update_self, hsn] at hw
        exact hb w (hw.trans hle))
      rw [Function.update_self, hsn] at key
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left key (norm_nonneg _)
    have hcont : Continuous
        (fun s : ℝ => ‖x 1‖ * (N * (s * ‖x 1‖) ^ n / (n.factorial : ℝ))) := by
      fun_prop
    have hI := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) zero_le_one
      (Filter.Eventually.of_forall hpt) (hcont.intervalIntegrable 0 1)
    have hfun : (fun s : ℝ => ‖x 1‖ * (N * (s * ‖x 1‖) ^ n / (n.factorial : ℝ))) =
        fun s => (‖x 1‖ * N * ‖x 1‖ ^ n / (n.factorial : ℝ)) * s ^ n := by
      funext s
      rw [mul_pow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul (‖x 1‖ * N * ‖x 1‖ ^ n / (n.factorial : ℝ))
      (fun s : ℝ => s ^ n), S_c_1_I1_bound_v1.int_pow] at hI
    refine hI.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
