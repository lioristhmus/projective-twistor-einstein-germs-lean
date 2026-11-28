module

public import ProjectiveTwistorEinsteinGerms.Analysis.ComplexPowerRadialAnalytic
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ComplexAnalyticPrimitive

open Set Filter MeasureTheory Metric ComplexPowerRadialAnalytic
open scoped Topology Interval

def J (E : ℂ → ℂ) (y : ℂ) : ℂ := powerRadialIntegral 1 E y

def primitive (E : ℂ → ℂ) (y : ℂ) : ℂ := y*J E y

theorem linear_scale_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℂ) : ‖(t : ℂ)*x‖ ≤ ‖x‖ := by
  simpa only [pow_one] using (show ‖(t : ℂ)^1*x‖ ≤ ‖x‖ from by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (power_parameter_norm 1 t ht) (norm_nonneg x))

theorem linear_scale_mem_ball (rho : ℝ) (x : ℂ) (hx : x ∈ ball (0 : ℂ) rho)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ)*x ∈ ball (0 : ℂ) rho := by
  simp only [mem_ball,dist_zero_right] at hx ⊢
  exact (linear_scale_norm t ht x).trans_lt hx

theorem linear_path_continuousOn (rho : ℝ) (E : ℂ → ℂ) (hE : ContinuousOn E (ball 0 rho))
    (x : ℂ) (hx : x ∈ ball (0 : ℂ) rho) :
    ContinuousOn (fun t : ℝ => E ((t : ℂ)*x)) (Icc (0 : ℝ) 1) :=
  hE.comp (by fun_prop) (fun t ht => linear_scale_mem_ball rho x hx t ht)

theorem linear_derivative_path_continuousOn (rho : ℝ) (E : ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ E (ball 0 rho)) (x : ℂ) (hx : x ∈ ball (0 : ℂ) rho) :
    ContinuousOn (fun t : ℝ => deriv E ((t : ℂ)*x)*(t : ℂ)) (Icc (0 : ℝ) 1) :=
  (linear_path_continuousOn rho (deriv E) hE.deriv.continuousOn x hx).mul (by fun_prop)

theorem hasDerivAt_J (rho : ℝ) (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E (ball 0 rho))
    (y : ℂ) (hy : y ∈ ball (0 : ℂ) rho) :
    HasDerivAt (J E) (∫ t in (0 : ℝ)..1, deriv E ((t : ℂ)*y)*(t : ℂ)) y := by
  have hyn : ‖y‖ < rho := by simpa only [mem_ball,dist_zero_right] using hy
  obtain ⟨r,hyr,hrho⟩ := exists_between hyn
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) rho := by
    intro x hx
    simp only [mem_closedBall,mem_ball,dist_zero_right] at hx ⊢
    exact hx.trans_lt hrho
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hE.deriv.continuousOn.mono hsub)
  let B : ℝ := max C 0
  let F (x : ℂ) (t : ℝ) : ℂ := E ((t : ℂ)*x)
  let F' (x : ℂ) (t : ℝ) : ℂ := deriv E ((t : ℂ)*x)*(t : ℂ)
  have hs : ball (0 : ℂ) r ∈ 𝓝 y :=
    isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hyr)
  have hball : ball (0 : ℂ) r ⊆ ball (0 : ℂ) rho := by
    intro x hx
    simp only [mem_ball,dist_zero_right] at hx ⊢
    exact hx.trans hrho
  have hF_int : IntervalIntegrable (F y) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (linear_path_continuousOn rho E hE.continuousOn y hy)
  have hF'_int : IntervalIntegrable (F' y) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (linear_derivative_path_continuousOn rho E hE y hy)
  have hF_meas : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hs] with x hx
    exact (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (linear_path_continuousOn rho E hE.continuousOn x (hball hx))).aestronglyMeasurable_restrict_uIoc
  have hbound : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ ball (0 : ℂ) r, ‖F' x t‖ ≤ B := by
    filter_upwards [] with t
    intro ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    have hxn : ‖x‖ < r := by simpa only [mem_ball,dist_zero_right] using hx
    have hu : (t : ℂ)*x ∈ closedBall (0 : ℂ) r := by
      simp only [mem_closedBall,dist_zero_right]
      exact ((linear_scale_norm t ht' x).trans_lt hxn).le
    change ‖deriv E ((t : ℂ)*x)*(t : ℂ)‖ ≤ B
    rw [norm_mul]
    have hb : 0 ≤ B := le_max_right C 0
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by simpa only [pow_one] using power_parameter_norm 1 t ht'
    calc
      ‖deriv E ((t : ℂ)*x)‖*‖(t : ℂ)‖ ≤ B*1 :=
        mul_le_mul ((hC _ hu).trans (le_max_left C 0)) ht_norm (norm_nonneg _) hb
      _ = B := mul_one _
  have hdiff : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ ball (0 : ℂ) r,
      HasDerivAt (fun x => F x t) (F' x t) x := by
    filter_upwards [] with t
    intro ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    have he := (hE _ (linear_scale_mem_ball rho x (hball hx) t ht')).differentiableAt.hasDerivAt
    simpa only [F,F',Function.comp_def,mul_one] using!
      he.comp x ((hasDerivAt_id' x).const_mul (t : ℂ))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (F := F) (F' := F') (x₀ := y) (s := ball (0 : ℂ) r)
    (a := (0 : ℝ)) (b := 1) (bound := fun _ => B)
    hs hF_meas hF_int hF'_int.aestronglyMeasurable_restrict_uIoc hbound intervalIntegrable_const hdiff
  have hj : J E = fun x => ∫ t in (0 : ℝ)..1, E ((t : ℂ)*x) := by
    funext x
    simp only [J,powerRadialIntegral,pow_one]
  rw [hj]
  exact h.2

theorem J_euler (rho : ℝ) (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E (ball 0 rho))
    (y : ℂ) (hy : y ∈ ball (0 : ℂ) rho) : J E y+y*deriv (J E) y = E y := by
  let F (t : ℝ) : ℂ := E ((t : ℂ)*y)
  let D (t : ℝ) : ℂ := deriv E ((t : ℂ)*y)*(t : ℂ)
  have hF : IntervalIntegrable F volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (linear_path_continuousOn rho E hE.continuousOn y hy)
  have hD : IntervalIntegrable D volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (linear_derivative_path_continuousOn rho E hE y hy)
  have hint : IntervalIntegrable (fun t => F t+y*D t) volume (0 : ℝ) 1 := hF.add (hD.const_mul y)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ)*E ((t : ℂ)*y)) (F t+y*D t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have he := (hE _ (linear_scale_mem_ball rho y hy t ht')).differentiableAt.hasDerivAt
    have h := (hasDerivAt_id' (t : ℂ)).mul (he.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const y))
    have hh : HasDerivAt (fun u : ℂ => u*E (u*y)) (F t+y*D t) (t : ℂ) :=
      h.congr_deriv (by dsimp [F,D]; ring)
    exact hh.comp_ofReal
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [(hasDerivAt_J rho E hE y hy).deriv]
  calc
    J E y+y*(∫ t in (0 : ℝ)..1, D t) = ∫ t in (0 : ℝ)..1, F t+y*D t := by
      rw [intervalIntegral.integral_add hF (hD.const_mul y),intervalIntegral.integral_const_mul]
      simp only [J,powerRadialIntegral,pow_one,F]
    _ = E y := by simpa [F,D] using hftc

theorem hasDerivAt_primitive (rho : ℝ) (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E (ball 0 rho))
    (y : ℂ) (hy : y ∈ ball (0 : ℂ) rho) : HasDerivAt (primitive E) (E y) y := by
  have hj := (hasDerivAt_J rho E hE y hy).differentiableAt.hasDerivAt
  exact ((hasDerivAt_id' y).mul hj).congr_deriv (by
    rw [one_mul]
    exact J_euler rho E hE y hy)

theorem primitive_zero (E : ℂ → ℂ) : primitive E 0 = 0 := by simp [primitive]

theorem primitive_analyticAt_zero (E : ℂ → ℂ) (hE : AnalyticAt ℂ E 0) :
    AnalyticAt ℂ (primitive E) 0 :=
  analyticAt_id.mul (powerRadialIntegral_analyticAt_zero 1 E hE)

theorem primitive_local_disk (E : ℂ → ℂ) (hE : AnalyticAt ℂ E 0) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ E (ball 0 r) ∧ AnalyticOnNhd ℂ (primitive E) (ball 0 r) ∧
      ∀ y ∈ ball (0 : ℂ) r, HasDerivAt (primitive E) (E y) y := by
  have hp := primitive_analyticAt_zero E hE
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hE.eventually_analyticAt.and hp.eventually_analyticAt)
  have he : AnalyticOnNhd ℂ E (ball 0 r) := fun y hy => (hsub hy).1
  exact ⟨r,hr,he,fun y hy => (hsub hy).2,fun y hy => hasDerivAt_primitive r E he y hy⟩

def scalarC (a b : ℝ) : ℂ := 3*(a : ℂ)-2*(b : ℂ)

def qDenominator (a b : ℝ) (y : ℂ) : ℂ := (1-(b : ℂ)*y)*(2+scalarC a b*y)

def q (a b : ℝ) (y : ℂ) : ℂ := (a : ℂ)*(1+(b : ℂ)*y)/qDenominator a b y

def actualPrimitive (a b : ℝ) : ℂ → ℂ := primitive (q a b)

theorem q_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (q a b) 0 := by
  unfold q qDenominator
  apply AnalyticAt.div
  · exact analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  · exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  · norm_num

theorem actualPrimitive_zero (a b : ℝ) : actualPrimitive a b 0 = 0 := primitive_zero _

/-- An actual analytic primitive of the original rational q,on one actual nonzero-denominator disk. -/
theorem actualPrimitive_local_disk (a b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ (q a b) (ball 0 r) ∧
      AnalyticOnNhd ℂ (actualPrimitive a b) (ball 0 r) ∧
      ∀ y ∈ ball (0 : ℂ) r, HasDerivAt (actualPrimitive a b) (q a b y) y ∧ qDenominator a b y ≠ 0 := by
  obtain ⟨r0,hr0,hq,hp,hderiv⟩ := primitive_local_disk (q a b) (q_analyticAt_zero a b)
  have ho : IsOpen {y : ℂ | qDenominator a b y ≠ 0} :=
    (isClosed_eq (by unfold qDenominator; fun_prop) continuous_const).isOpen_compl
  have hn : ball (0 : ℂ) r0 ∩ {y : ℂ | qDenominator a b y ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    inter_mem (ball_mem_nhds _ hr0) (ho.mem_nhds (by simp [qDenominator]))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r,hr,hq.mono (fun y hy => (hsub hy).1),hp.mono (fun y hy => (hsub hy).1),
    fun y hy => ⟨hderiv y (hsub hy).1,(hsub hy).2⟩⟩

end ProjectiveTwistorEinsteinGerms.ComplexAnalyticPrimitive
