module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanCoframe

/-!
# The actual inverse of the original ten-dimensional native coframe

The coframe sends coordinate tangent vectors to the original ten Lie-algebra
components. Its matrix has row k, column i equal to `C.columns x i k`.
The existing operator norm on `Fin 10 → ℂ` is used; the Record norm and physical
decoder radius are unchanged. The positive inverse domain is pointwise in C.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanInverse

open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanCoframe
open scoped Topology BigOperators

abbrev End := Column →L[ℂ] Column

variable {A R M : ℝ} {X₀ : Record R}

/-- The actual coframe, with coordinate columns rather than transposed action. -/
def coframe (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) : End :=
  ∑ i : Fin 10, (ContinuousLinearMap.proj i).smulRight (C.columns x i)

theorem coframe_apply (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x v : Column) (k : Fin 10) :
    coframe C x v k = ∑ i : Fin 10, C.columns x i k * v i := by
  simp [coframe, mul_comm]

theorem coframe_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    coframe C 0 = 1 := by
  ext v k
  simp [coframe_apply, C.mark_columns, Pi.single_apply]

theorem analyticAt_coframe (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (coframe C) x := by
  have hcol := C.analytic_columns x hx
  have hi (i : Fin 10) : AnalyticAt ℂ (fun y => C.columns y i) x :=
    analyticAt_pi_iff.mp hcol i
  have hs (i : Fin 10) : AnalyticAt ℂ
      (fun y : Column => (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
        (C.columns y i)) x := by
    exact AnalyticAt.comp (f := fun y : Column => C.columns y i)
      ((ContinuousLinearMap.smulRightL ℂ Column Column
        (ContinuousLinearMap.proj i)).analyticAt (C.columns x i)) (hi i)
  change AnalyticAt ℂ (fun y : Column => ∑ i : Fin 10,
    (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight (C.columns y i)) x
  exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => hs i)

/-- A unit is constructed from closeness to the actual marked identity. -/
theorem isUnit_of_near_one (T : End) (h : ‖1 - T‖ < (1 / 2 : ℝ)) : IsUnit T := by
  have ht : ‖1 - T‖ < 1 := h.trans (by norm_num)
  have he : (1 : End) - (1 - T) = T := by abel
  simpa only [Units.val_oneSub, he] using (Units.oneSub (1 - T) ht).isUnit

theorem norm_inverse_le_two (T : End) (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    ‖Ring.inverse T‖ ≤ 2 := by
  have hTI := Ring.mul_inverse_cancel T (isUnit_of_near_one T h)
  have he : Ring.inverse T = 1 + (1 - T) * Ring.inverse T := by
    rw [sub_mul, one_mul, hTI]
    abel
  have hb : ‖Ring.inverse T‖ ≤ 1 + ‖1 - T‖ * ‖Ring.inverse T‖ := by
    calc
      _ = ‖1 + (1 - T) * Ring.inverse T‖ := congrArg norm he
      _ ≤ ‖(1 : End)‖ + ‖(1 - T) * Ring.inverse T‖ := norm_add_le _ _
      _ ≤ 1 + ‖1 - T‖ * ‖Ring.inverse T‖ := by
        rw [norm_one]
        exact add_le_add (le_refl 1) (norm_mul_le (1 - T) (Ring.inverse T))
  have hm := mul_le_mul_of_nonneg_right h.le (norm_nonneg (Ring.inverse T))
  linarith

def inverseCoframe (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) : End :=
  Ring.inverse (coframe C x)

theorem coframe_inverse (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    coframe C x * inverseCoframe C x = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_of_near_one _ h)

theorem inverse_coframe (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    inverseCoframe C x * coframe C x = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_near_one _ h)

theorem inverseCoframe_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    inverseCoframe C 0 = 1 := by
  simp [inverseCoframe, coframe_mark]

theorem analyticAt_inverseCoframe (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) : AnalyticAt ℂ (inverseCoframe C) x := by
  exact (analyticOnNhd_inverse (𝕜 := ℂ) (A := End) (coframe C x)
    (isUnit_of_near_one _ h)).comp (analyticAt_coframe C x hx)

/-- Actual dual-frame column k. The coframe output split, rather than these
inverse columns, will define the horizontal and vertical one-forms. -/
def frameColumn (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (k : Fin 10) : Column := inverseCoframe C x (Pi.single k (1 : ℂ))

theorem coframe_frameColumn (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (k : Fin 10) :
    coframe C x (frameColumn C x k) = Pi.single k (1 : ℂ) := by
  exact congrArg (fun T : End => T (Pi.single k (1 : ℂ))) (coframe_inverse C x h)

/-- One positive domain works simultaneously for every matrix entry of the
actual coframe and its analytic inverse. No bounded-family radius is claimed. -/
theorem exists_inverse_radius (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      AnalyticOnNhd ℂ (inverseCoframe C) (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball (0 : Column) r,
        ‖1 - coframe C x‖ < (1 / 2 : ℝ) ∧
        coframe C x * inverseCoframe C x = 1 ∧
        inverseCoframe C x * coframe C x = 1 ∧ ‖inverseCoframe C x‖ ≤ 2 := by
  have hzero : (0 : Column) ∈ Metric.ball (0 : Column) C.radius :=
    Metric.mem_ball_self C.radius_pos
  have hc : ContinuousAt (fun x => ‖1 - coframe C x‖) (0 : Column) :=
    (continuousAt_const.sub (analyticAt_coframe C 0 hzero).continuousAt).norm
  have hmark : ‖1 - coframe C 0‖ < (1 / 2 : ℝ) := by
    rw [coframe_mark, sub_self, norm_zero]
    norm_num
  have hsmall : ∀ᶠ x in nhds (0 : Column), ‖1 - coframe C x‖ < (1 / 2 : ℝ) :=
    hc.eventually (gt_mem_nhds hmark)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let r := min s C.radius
  have hr : 0 < r := lt_min hs C.radius_pos
  have hrC : r ≤ C.radius := min_le_right _ _
  have hclose (x : Column) (hx : x ∈ Metric.ball 0 r) :
      ‖1 - coframe C x‖ < (1 / 2 : ℝ) :=
    hball ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  refine ⟨r,hr,hrC,?_,?_⟩
  · intro x hx
    exact analyticAt_inverseCoframe C x (Metric.ball_subset_ball hrC hx) (hclose x hx)
  · intro x hx
    exact ⟨hclose x hx, coframe_inverse C x (hclose x hx),
      inverse_coframe C x (hclose x hx), norm_inverse_le_two _ (hclose x hx)⟩

/-- Original source-only endpoint: the native chart, full coframe, positive
inverse domain, actual inverse identities, analyticity and bound are outputs. -/
theorem exists_original_ten_invertible_coframe (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ coframe C 0 = 1 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
        AnalyticOnNhd ℂ (inverseCoframe C) (Metric.ball 0 r) ∧
        ∀ x ∈ Metric.ball (0 : Column) r,
          ‖1 - coframe C x‖ < (1 / 2 : ℝ) ∧
          coframe C x * inverseCoframe C x = 1 ∧
          inverseCoframe C x * coframe C x = 1 ∧ ‖inverseCoframe C x‖ ≤ 2 := by
  obtain ⟨C,hC,hcoframe⟩ := exists_original_ten_coframe_chart R M hR hM X₀ hX₀
  exact ⟨C,hC,hcoframe,coframe_mark C,exists_inverse_radius C⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanInverse
