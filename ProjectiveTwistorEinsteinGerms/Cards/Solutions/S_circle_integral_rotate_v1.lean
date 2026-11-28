module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_circle_integral_rotate
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_circle_integral_rotate_v1 : T_circle_integral_rotate := by
  unfold T_circle_integral_rotate
  intro f R z hz
  have hzt : circleMap 0 1 (Complex.arg z) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one] at h
    rw [circleMap_zero, Complex.ofReal_one]
    exact h
  rw [← hzt]
  generalize Complex.arg z = t
  have key : ∀ θ : ℝ, circleMap 0 1 t * circleMap 0 R θ = circleMap 0 R (θ + t) := by
    intro θ
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  let φ : ℝ → ℂ := fun θ => circleMap 0 R θ * Complex.I * f (circleMap 0 R θ)
  have hper : Function.Periodic φ (2 * Real.pi) := fun θ => by
    simp only [φ, periodic_circleMap 0 R θ]
  have lhs : circleIntegral f 0 R = ∫ θ in (0 : ℝ)..2 * Real.pi, φ θ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, φ]
  have rhs : circleMap 0 1 t * circleIntegral (fun v => f (circleMap 0 1 t * v)) 0 R =
      ∫ θ in (0 : ℝ)..2 * Real.pi, φ (θ + t) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [φ, ← key]
    ring
  rw [lhs, rhs, intervalIntegral.integral_comp_add_right φ t, zero_add, add_comm (2 * Real.pi) t,
    hper.intervalIntegral_add_eq t 0, zero_add]

end ProjectiveTwistorEinsteinGerms.Cards
