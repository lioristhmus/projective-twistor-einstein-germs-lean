module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_winding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex

/-- The derivative of the principal logarithm on the slit plane (as the local inverse of
`exp`). -/
theorem S_cousin_rect_winding_v1.hasDerivAt_log {x : ℂ} (h : x ∈ slitPlane) :
    HasDerivAt log x⁻¹ x := by
  have h0 : x ≠ 0 := slitPlane_ne_zero h
  have hf : HasDerivAt exp x (log x) := by
    have := hasDerivAt_exp (log x)
    rwa [exp_log h0] at this
  exact hf.of_local_left_inverse (continuousAt_clog h) h0
    ((eventually_ne_nhds h0).mono fun y hy => exp_log hy)

/-- Horizontal sides. -/
theorem S_cousin_rect_winding_v1.ftc_h (A ζ : ℂ) (a b : ℝ)
    (h : ∀ x ∈ Set.uIcc a b, (x : ℂ) + A - ζ ∈ slitPlane) :
    ∫ x : ℝ in a..b, ((x : ℂ) + A - ζ)⁻¹ = log ((b : ℂ) + A - ζ) - log ((a : ℂ) + A - ζ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => log ((x : ℂ) + A - ζ)) (fun x hx => ?_) ?_
  · have h1 : HasDerivAt (fun t : ℂ => t + A - ζ) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x : ℂ)).add_const A).sub_const ζ
    have h2 := ((S_cousin_rect_winding_v1.hasDerivAt_log (h x hx)).comp (x : ℂ) h1).comp_ofReal
    simpa only [mul_one, Function.comp_def] using h2
  · refine ContinuousOn.intervalIntegrable ?_
    exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
      (fun x hx => slitPlane_ne_zero (h x hx))

/-- Right side. -/
theorem S_cousin_rect_winding_v1.ftc_v (A ζ : ℂ) (a b : ℝ)
    (h : ∀ y ∈ Set.uIcc a b, A + (y : ℂ) * I - ζ ∈ slitPlane) :
    I * ∫ y : ℝ in a..b, (A + (y : ℂ) * I - ζ)⁻¹ =
      log (A + (b : ℂ) * I - ζ) - log (A + (a : ℂ) * I - ζ) := by
  have key : ∫ y : ℝ in a..b, (A + (y : ℂ) * I - ζ)⁻¹ * I =
      log (A + (b : ℂ) * I - ζ) - log (A + (a : ℂ) * I - ζ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (A + (y : ℂ) * I - ζ)) (fun y hy => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℂ => A + t * I - ζ) (1 * I) (y : ℂ) :=
        (((hasDerivAt_id' (y : ℂ)).mul_const I).const_add A).sub_const ζ
      have h2 := ((S_cousin_rect_winding_v1.hasDerivAt_log (h y hy)).comp (y : ℂ) h1).comp_ofReal
      simpa only [one_mul, Function.comp_def] using h2
    · refine ContinuousOn.intervalIntegrable ?_
      exact (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ (fun y hy => slitPlane_ne_zero (h y hy))).mul
        continuousOn_const
  rw [intervalIntegral.integral_mul_const] at key
  rw [mul_comm]
  exact key

/-- Left side (crossing the negative real axis: use `log (-u)`). -/
theorem S_cousin_rect_winding_v1.ftc_v' (A ζ : ℂ) (a b : ℝ)
    (h : ∀ y ∈ Set.uIcc a b, -(A + (y : ℂ) * I - ζ) ∈ slitPlane) :
    I * ∫ y : ℝ in a..b, (A + (y : ℂ) * I - ζ)⁻¹ =
      log (-(A + (b : ℂ) * I - ζ)) - log (-(A + (a : ℂ) * I - ζ)) := by
  have key : ∫ y : ℝ in a..b, (A + (y : ℂ) * I - ζ)⁻¹ * I =
      log (-(A + (b : ℂ) * I - ζ)) - log (-(A + (a : ℂ) * I - ζ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (-(A + (y : ℂ) * I - ζ))) (fun y hy => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℂ => -(A + t * I - ζ)) (-(1 * I)) (y : ℂ) :=
        ((((hasDerivAt_id' (y : ℂ)).mul_const I).const_add A).sub_const ζ).neg
      have h2 := ((S_cousin_rect_winding_v1.hasDerivAt_log (h y hy)).comp (y : ℂ) h1).comp_ofReal
      have e : (-(A + (y : ℂ) * I - ζ))⁻¹ * -(1 * I) = (A + (y : ℂ) * I - ζ)⁻¹ * I := by
        rw [inv_neg, neg_mul_neg, one_mul]
      rw [e] at h2
      simpa only [Function.comp_def] using h2
    · have hne : ∀ y ∈ Set.uIcc a b, A + (y : ℂ) * I - ζ ≠ 0 := fun y hy h0 => by
        have := slitPlane_ne_zero (h y hy)
        rw [h0, neg_zero] at this
        exact this rfl
      refine ContinuousOn.intervalIntegrable ?_
      exact (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ hne).mul continuousOn_const
  rw [intervalIntegral.integral_mul_const] at key
  rw [mul_comm]
  exact key

theorem S_cousin_rect_winding_v1.log_sub_log_neg_pos (u : ℂ) (hu : 0 < u.im) :
    log u - log (-u) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

theorem S_cousin_rect_winding_v1.log_sub_log_neg_neg (u : ℂ) (hu : u.im < 0) :
    log u - log (-u) = -((Real.pi : ℂ) * I) := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

theorem S_cousin_rect_winding_v1 : T_cousin_rect_winding := by
  intro z w ζ h1 h2 h3 h4
  have hb := S_cousin_rect_winding_v1.ftc_h ((z.im : ℂ) * I) ζ z.re w.re (fun x _ => by
    rw [mem_slitPlane_iff]
    right
    have : ((x : ℂ) + (z.im : ℂ) * I - ζ).im = z.im - ζ.im := by simp
    rw [this]
    exact (show z.im - ζ.im < 0 by linarith).ne)
  have ht := S_cousin_rect_winding_v1.ftc_h ((w.im : ℂ) * I) ζ z.re w.re (fun x _ => by
    rw [mem_slitPlane_iff]
    right
    have : ((x : ℂ) + (w.im : ℂ) * I - ζ).im = w.im - ζ.im := by simp
    rw [this]
    exact (show 0 < w.im - ζ.im by linarith).ne')
  have hr := S_cousin_rect_winding_v1.ftc_v (w.re : ℂ) ζ z.im w.im (fun y _ => by
    rw [mem_slitPlane_iff]
    left
    have : ((w.re : ℂ) + (y : ℂ) * I - ζ).re = w.re - ζ.re := by simp
    rw [this]
    linarith)
  have hl := S_cousin_rect_winding_v1.ftc_v' (z.re : ℂ) ζ z.im w.im (fun y _ => by
    rw [mem_slitPlane_iff]
    left
    have : (-((z.re : ℂ) + (y : ℂ) * I - ζ)).re = -(z.re - ζ.re) := by simp
    rw [this]
    linarith)
  have hp := S_cousin_rect_winding_v1.log_sub_log_neg_pos ((z.re : ℂ) + (w.im : ℂ) * I - ζ)
    (by simp; linarith)
  have hn := S_cousin_rect_winding_v1.log_sub_log_neg_neg ((z.re : ℂ) + (z.im : ℂ) * I - ζ)
    (by simp; linarith)
  rw [hb, ht, hr, hl]
  linear_combination hp - hn

end ProjectiveTwistorEinsteinGerms.Cards
