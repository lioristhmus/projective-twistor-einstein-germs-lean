module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ComplexRadialIntegral

open Set Filter MeasureTheory
open scoped Topology Interval

def radialIntegral (E : ℂ → ℂ) (y : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, E ((t : ℂ)^2*y)

theorem square_parameter_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ)^2‖ ≤ 1 := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  simpa only [one_pow] using (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2

theorem square_scale_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    ‖(t : ℂ)^2*x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (square_parameter_norm t ht) (norm_nonneg x)

theorem square_scale_mem_ball (rho : ℝ) (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) rho)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ)^2*x ∈ Metric.ball (0 : ℂ) rho := by
  simp only [Metric.mem_ball,dist_zero_right] at hx ⊢
  exact (square_scale_norm t ht x).trans_lt hx

theorem path_continuousOn (rho : ℝ) (E : ℂ → ℂ) (hE : ContinuousOn E (Metric.ball 0 rho))
    (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) rho) :
    ContinuousOn (fun t : ℝ => E ((t : ℂ)^2*x)) (Icc (0 : ℝ) 1) :=
  hE.comp (by fun_prop) (fun t ht => square_scale_mem_ball rho x hx t ht)

theorem derivative_path_continuousOn (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (Metric.ball 0 rho)) (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) rho) :
    ContinuousOn (fun t : ℝ => deriv E ((t : ℂ)^2*x)*(t : ℂ)^2) (Icc (0 : ℝ) 1) :=
  (path_continuousOn rho (deriv E) hE.deriv.continuousOn x hx).mul (by fun_prop)

/-- The domination bound is derived on a compact intermediate disk,not supplied as a field. -/
theorem hasDerivAt_radialIntegral (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (Metric.ball 0 rho)) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) rho) :
    HasDerivAt (radialIntegral E)
      (∫ t in (0 : ℝ)..1, deriv E ((t : ℂ)^2*y)*(t : ℂ)^2) y := by
  have hyn : ‖y‖ < rho := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  obtain ⟨r,hyr,hrho⟩ := exists_between hyn
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) rho := by
    intro x hx
    simp only [Metric.mem_closedBall,Metric.mem_ball,dist_zero_right] at hx ⊢
    exact hx.trans_lt hrho
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hE.deriv.continuousOn.mono hsub)
  let B : ℝ := max C 0
  let F (x : ℂ) (t : ℝ) : ℂ := E ((t : ℂ)^2*x)
  let F' (x : ℂ) (t : ℝ) : ℂ := deriv E ((t : ℂ)^2*x)*(t : ℂ)^2
  have hs : Metric.ball (0 : ℂ) r ∈ 𝓝 y :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hyr)
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) rho := by
    intro x hx
    simp only [Metric.mem_ball,dist_zero_right] at hx ⊢
    exact hx.trans hrho
  have hF_int : IntervalIntegrable (F y) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (path_continuousOn rho E hE.continuousOn y hy)
  have hF'_int : IntervalIntegrable (F' y) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (derivative_path_continuousOn rho E hE y hy)
  have hF_meas : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hs] with x hx
    exact (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (path_continuousOn rho E hE.continuousOn x (hball hx))).aestronglyMeasurable_restrict_uIoc
  have hbound : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Metric.ball (0 : ℂ) r, ‖F' x t‖ ≤ B := by
    filter_upwards [] with t
    intro ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    have hxn : ‖x‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hu : (t : ℂ)^2*x ∈ Metric.closedBall (0 : ℂ) r := by
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact ((square_scale_norm t ht' x).trans_lt hxn).le
    change ‖deriv E ((t : ℂ)^2*x)*(t : ℂ)^2‖ ≤ B
    rw [norm_mul]
    have hb : 0 ≤ B := le_max_right C 0
    calc
      ‖deriv E ((t : ℂ)^2*x)‖*‖(t : ℂ)^2‖ ≤ B*1 :=
        mul_le_mul ((hC _ hu).trans (le_max_left C 0)) (square_parameter_norm t ht') (norm_nonneg _) hb
      _ = B := mul_one _
  have hdiff : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun x => F x t) (F' x t) x := by
    filter_upwards [] with t
    intro ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    have he := (hE _ (square_scale_mem_ball rho x (hball hx) t ht')).differentiableAt.hasDerivAt
    simpa only [F,F',Function.comp_def,mul_one] using!
      he.comp x ((hasDerivAt_id' x).const_mul ((t : ℂ)^2))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (F := F) (F' := F') (x₀ := y) (s := Metric.ball (0 : ℂ) r)
    (a := (0 : ℝ)) (b := 1) (bound := fun _ => B)
    hs hF_meas hF_int hF'_int.aestronglyMeasurable_restrict_uIoc hbound intervalIntegrable_const hdiff
  exact h.2

theorem deriv_radialIntegral (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (Metric.ball 0 rho)) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) rho) :
    deriv (radialIntegral E) y = ∫ t in (0 : ℝ)..1, deriv E ((t : ℂ)^2*y)*(t : ℂ)^2 :=
  (hasDerivAt_radialIntegral rho E hE y hy).deriv

theorem radialIntegral_differentiableOn (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (Metric.ball 0 rho)) :
    DifferentiableOn ℂ (radialIntegral E) (Metric.ball 0 rho) :=
  fun y hy => (hasDerivAt_radialIntegral rho E hE y hy).differentiableAt.differentiableWithinAt

/-- The Euler identity follows from the actual real interval FTC on t*E(t²*y). -/
theorem radialIntegral_euler (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (Metric.ball 0 rho)) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) rho) :
    radialIntegral E y+(2 : ℂ)*y*deriv (radialIntegral E) y = E y := by
  let F (t : ℝ) : ℂ := E ((t : ℂ)^2*y)
  let D (t : ℝ) : ℂ := deriv E ((t : ℂ)^2*y)*(t : ℂ)^2
  have hF : IntervalIntegrable F volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (path_continuousOn rho E hE.continuousOn y hy)
  have hD : IntervalIntegrable D volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (derivative_path_continuousOn rho E hE y hy)
  have hint : IntervalIntegrable (fun t => F t+(2 : ℂ)*y*D t) volume (0 : ℝ) 1 :=
    hF.add (hD.const_mul _)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ)*E ((t : ℂ)^2*y)) (F t+(2 : ℂ)*y*D t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have he := (hE _ (square_scale_mem_ball rho y hy t ht')).differentiableAt.hasDerivAt
    have hinner := ((hasDerivAt_id' (t : ℂ)).pow 2).mul_const y
    have h := (hasDerivAt_id' (t : ℂ)).mul (he.comp (t : ℂ) hinner)
    have hh : HasDerivAt (fun u : ℂ => u*E (u^2*y)) (F t+(2 : ℂ)*y*D t) (t : ℂ) :=
      h.congr_deriv (by dsimp [F,D]; ring)
    exact hh.comp_ofReal
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [deriv_radialIntegral rho E hE y hy]
  calc
    radialIntegral E y+(2 : ℂ)*y*(∫ t in (0 : ℝ)..1, D t) =
        ∫ t in (0 : ℝ)..1, F t+(2 : ℂ)*y*D t := by
      rw [intervalIntegral.integral_add hF (hD.const_mul _),intervalIntegral.integral_const_mul]
      rfl
    _ = E y := by simpa [F,D] using hftc

theorem radialIntegral_zero (E : ℂ → ℂ) : radialIntegral E 0 = E 0 := by
  simp [radialIntegral]

end ProjectiveTwistorEinsteinGerms.ComplexRadialIntegral
