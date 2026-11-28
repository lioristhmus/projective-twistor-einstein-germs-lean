module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Actual local inversion at an identity mark in a complex operator algebra

The inverse is Ring.inverse, not an existence witness. Every domain below is
pointwise in the input analytic map; this lemma asserts no family uniformity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AnalyticMarkedOperatorInverse

open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E] [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [Nontrivial E] in
theorem isUnit_of_near_one (T : E →L[ℂ] E) (h : ‖1 - T‖ < (1 / 2 : ℝ)) : IsUnit T := by
  have ht : ‖1 - T‖ < 1 := h.trans (by norm_num)
  have he : (1 : E →L[ℂ] E) - (1 - T) = T := by abel
  simpa only [Units.val_oneSub, he] using (Units.oneSub (1 - T) ht).isUnit

omit [CompleteSpace E] in
theorem norm_le_two (T : E →L[ℂ] E) (h : ‖1 - T‖ < (1 / 2 : ℝ)) : ‖T‖ ≤ 2 := by
  have he : T = 1 - (1 - T) := by abel
  have hb : ‖T‖ ≤ 1 + ‖1 - T‖ := by
    calc
      _ = ‖1 - (1 - T)‖ := congrArg norm he
      _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖1 - T‖ := norm_sub_le _ _
      _ = _ := by rw [norm_one]
  linarith

theorem norm_inverse_le_two (T : E →L[ℂ] E) (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    ‖Ring.inverse T‖ ≤ 2 := by
  have hTI := Ring.mul_inverse_cancel T (isUnit_of_near_one T h)
  have he : Ring.inverse T = 1 + (1 - T) * Ring.inverse T := by
    rw [sub_mul, one_mul, hTI]
    abel
  have hb : ‖Ring.inverse T‖ ≤ 1 + ‖1 - T‖ * ‖Ring.inverse T‖ := by
    calc
      _ = ‖1 + (1 - T) * Ring.inverse T‖ := congrArg norm he
      _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖(1 - T) * Ring.inverse T‖ := norm_add_le _ _
      _ ≤ 1 + ‖1 - T‖ * ‖Ring.inverse T‖ := by
        rw [norm_one]
        exact add_le_add (le_refl 1) (norm_mul_le (1 - T) (Ring.inverse T))
  have hm := mul_le_mul_of_nonneg_right h.le (norm_nonneg (Ring.inverse T))
  linarith

omit [Nontrivial E] in
theorem analyticAt_inverse {a : V → E →L[ℂ] E} {x : V}
    (ha : AnalyticAt ℂ a x) (h : ‖1 - a x‖ < (1 / 2 : ℝ)) :
    AnalyticAt ℂ (fun y => Ring.inverse (a y)) x := by
  exact (analyticOnNhd_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) (a x)
    (isUnit_of_near_one _ h)).comp (f := a) ha

/-- One actual positive smaller ball carries both-sided inversion, analyticity
and the bounds 2 for the operator and its actual inverse. -/
theorem exists_marked_inverse_ball (a : V → E →L[ℂ] E) (r : ℝ) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ a (Metric.ball 0 r)) (hmark : a 0 = 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      AnalyticOnNhd ℂ (fun y => Ring.inverse (a y)) (Metric.ball 0 s) ∧
      ∀ x ∈ Metric.ball (0 : V) s, ‖1 - a x‖ < (1 / 2 : ℝ) ∧
        a x * Ring.inverse (a x) = 1 ∧ Ring.inverse (a x) * a x = 1 ∧
        ‖a x‖ ≤ 2 ∧ ‖Ring.inverse (a x)‖ ≤ 2 := by
  have hzero : (0 : V) ∈ Metric.ball (0 : V) r := Metric.mem_ball_self hr
  have hc : ContinuousAt (fun x => ‖1 - a x‖) (0 : V) :=
    (continuousAt_const.sub (ha 0 hzero).continuousAt).norm
  have hm : ‖1 - a 0‖ < (1 / 2 : ℝ) := by
    rw [hmark, sub_self, norm_zero]
    norm_num
  have hsmall : ∀ᶠ x in nhds (0 : V), ‖1 - a x‖ < (1 / 2 : ℝ) :=
    hc.eventually (gt_mem_nhds hm)
  obtain ⟨t, ht, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let s := min t r
  have hs : 0 < s := lt_min ht hr
  have hsr : s ≤ r := min_le_right _ _
  have hclose (x : V) (hx : x ∈ Metric.ball 0 s) : ‖1 - a x‖ < (1 / 2 : ℝ) :=
    hball ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  refine ⟨s,hs,hsr,?_,?_⟩
  · intro x hx
    exact analyticAt_inverse (ha x (Metric.ball_subset_ball hsr hx)) (hclose x hx)
  · intro x hx
    have hu := isUnit_of_near_one (a x) (hclose x hx)
    exact ⟨hclose x hx, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu,
      norm_le_two _ (hclose x hx), norm_inverse_le_two _ (hclose x hx)⟩

end ProjectiveTwistorEinsteinGerms.AnalyticMarkedOperatorInverse
