module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_coboundary_contour_zero
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric

/-- `∮_{|ζ|=1} ζ^j ζ^{-(n+1)} A_S(ζ⁻¹) dζ` is independent of the radius `ρ ≥ 1` and bounded by
`2π M / ρ`, hence zero. -/
theorem S_cousin_p1_coboundary_contour_zero_v1.south (AS : ℂ → ℂ) (n j : ℕ) (R : ℝ)
    (hR : 1 < R) (hAS : DifferentiableOn ℂ AS (ball (0 : ℂ) R)) (hj : j < n) :
    (∮ ζ in C(0, 1), ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹)) = 0 := by
  set h : ℂ → ℂ := fun ζ => ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹)
  -- `h` is holomorphic on `|ζ| > R⁻¹`
  have hR0 : 0 < R := by linarith
  have hdiff : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → DifferentiableAt ℂ h ζ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ; linarith
    have hin : ζ⁻¹ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_inv]
      calc ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ
        _ < R := hR
    have hi : DifferentiableAt ℂ (fun y : ℂ => y⁻¹) ζ := differentiableAt_inv (𝕜 := ℂ) hζ0
    exact (differentiableAt_id.pow j).mul ((hi.pow (n + 1)).mul
      ((hAS.differentiableAt (isOpen_ball.mem_nhds hin)).comp ζ hi))
  have hcont : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ContinuousAt h ζ := fun ζ hζ => (hdiff ζ hζ).continuousAt
  -- a bound for `A_S` on the closed unit disc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hAS.continuousOn.mono (closedBall_subset_ball hR))
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hbound : ∀ ρ : ℝ, 1 ≤ ρ → ‖∮ ζ in C(0, 1), h ζ‖ ≤ 2 * Real.pi * max M 0 / ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith
    have heq : (∮ ζ in C(0, ρ), h ζ) = ∮ ζ in C(0, 1), h ζ :=
      circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos hρ countable_empty
        (fun ζ hζ => (hcont ζ (by simpa using hζ.2)).continuousWithinAt)
        (fun ζ hζ => hdiff ζ (by
          have := hζ.1.2
          rw [mem_closedBall_zero_iff, not_le] at this
          exact this.le))
    rw [← heq]
    have hle : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖h ζ‖ ≤ ρ⁻¹ ^ 2 * max M 0 := by
      intro ζ hζ
      have hn : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.1 hζ
      have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
      have hu : ‖ζ⁻¹‖ = ρ⁻¹ := by rw [norm_inv, hn]
      have hu1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
      have hsplit' : ∀ k : ℕ, ζ ^ j * ζ⁻¹ ^ (j + k) = ζ⁻¹ ^ k := by
        intro k
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
      have hsplit : ζ ^ j * ζ⁻¹ ^ (n + 1) = ζ⁻¹ ^ (n + 1 - j) := by
        have := hsplit' (n + 1 - j)
        rwa [show j + (n + 1 - j) = n + 1 by omega] at this
      have hAb : ‖AS ζ⁻¹‖ ≤ max M 0 :=
        (hM ζ⁻¹ (by rw [mem_closedBall_zero_iff, hu]; exact hu1)).trans (le_max_left _ _)
      show ‖ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹)‖ ≤ ρ⁻¹ ^ 2 * max M 0
      rw [← mul_assoc, hsplit, norm_mul, norm_pow, hu]
      have hp : ρ⁻¹ ^ (n + 1 - j) ≤ ρ⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (inv_nonneg.2 hρ0.le) hu1 (by omega)
      exact mul_le_mul hp hAb (norm_nonneg _) (by positivity)
    calc ‖∮ ζ in C(0, ρ), h ζ‖ ≤ 2 * Real.pi * ρ * (ρ⁻¹ ^ 2 * max M 0) :=
          circleIntegral.norm_integral_le_of_norm_le_const hρ0.le hle
      _ = 2 * Real.pi * max M 0 / ρ := by
          rw [div_eq_mul_inv]
          linear_combination (2 * Real.pi * max M 0 * ρ⁻¹) * mul_inv_cancel₀ hρ0.ne'
  -- let `ρ → ∞`
  by_contra hne
  have hpos : 0 < ‖∮ ζ in C(0, 1), h ζ‖ := norm_pos_iff.2 hne
  set ρ : ℝ := max 1 (2 * Real.pi * max M 0 / ‖∮ ζ in C(0, 1), h ζ‖ + 1)
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ2 : 2 * Real.pi * max M 0 / ‖∮ ζ in C(0, 1), h ζ‖ < ρ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hb := hbound ρ hρ1
  rw [div_lt_iff₀ hpos] at hρ2
  rw [le_div_iff₀ (by linarith)] at hb
  linarith

theorem S_cousin_p1_coboundary_contour_zero_v1 : T_cousin_p1_coboundary_contour_zero := by
  intro AN AS n R hR hAN hAS j hj
  have hzp : ∀ ζ : ℂ, ζ ^ (-((n : ℤ) + 1)) = ζ⁻¹ ^ (n + 1) := fun ζ => by
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) from (Nat.cast_succ n).symm,
      zpow_natCast, inv_pow]
  have hball : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hN : (∮ ζ in C(0, 1), ζ ^ j * AN ζ) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty
      ((continuousOn_id.pow j).mul (hAN.continuousOn.mono hball))
      (fun ζ hζ => (differentiableAt_id.pow j).mul
        (hAN.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hζ.1))))
  have hS := S_cousin_p1_coboundary_contour_zero_v1.south AS n j R hR hAS hj
  have hcS : CircleIntegrable (fun ζ : ℂ => ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
    have hn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hin : ζ⁻¹ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_inv, hn, inv_one]; exact hR
    exact ((continuousAt_id.pow j).mul (((continuousAt_inv₀ hζ0).pow (n + 1)).mul
      ((hAS.continuousOn.continuousAt (isOpen_ball.mem_nhds hin)).comp
        (continuousAt_inv₀ hζ0)))).continuousWithinAt
  have hcN : CircleIntegrable (fun ζ : ℂ => ζ ^ j * AN ζ) 0 1 :=
    ((continuousOn_id.pow j).mul (hAN.continuousOn.mono
      (sphere_subset_closedBall.trans hball))).circleIntegrable zero_le_one
  have e : EqOn (fun ζ : ℂ => ζ ^ j * (ζ ^ (-((n : ℤ) + 1)) * AS ζ⁻¹ - AN ζ))
      (fun ζ => ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹) - ζ ^ j * AN ζ) (sphere (0 : ℂ) 1) := by
    intro ζ _
    show ζ ^ j * (ζ ^ (-((n : ℤ) + 1)) * AS ζ⁻¹ - AN ζ) =
      ζ ^ j * (ζ⁻¹ ^ (n + 1) * AS ζ⁻¹) - ζ ^ j * AN ζ
    rw [hzp]
    ring
  rw [circleIntegral.integral_congr zero_le_one e, circleIntegral.integral_sub hcS hcN, hS, hN,
    sub_zero]

end ProjectiveTwistorEinsteinGerms.Cards
