module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalCartanMetric

/-!
# A positive actual metric domain from the original source alone

Both entry arrays have the literal finite product norm. A single positive
pointwise shrink bounds the metric and its actual inverse. The numerical bound
is fixed at the mark, but the radius depends on C: no family uniformity follows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalMetricDomain

open FixedTangent PlaneWaves ActualGroupedAnalyticRecordSpace
open OriginalCartanTransport OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalNativeCartanForms OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open scoped Topology

def etaValues : MatrixValues := fun a b => FixedTangent.metric a b

def entryBound : ℝ := ‖etaValues‖ + 1

theorem entryBound_pos : 0 < entryBound := by
  change 0 < ‖etaValues‖ + 1
  linarith [norm_nonneg etaValues]

variable {A R M : ℝ} {X₀ : Record R}

def metricValues (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) : MatrixValues :=
  fun a b => actualMetric C x a b

def inverseValues (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) : MatrixValues :=
  fun a b => actualInverse C x a b

theorem metricValues_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    metricValues C 0 = etaValues := by
  funext a b
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) (actualMetric_mark C)

theorem inverseValues_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    inverseValues C 0 = etaValues := by
  funext a b
  have h := congrArg (fun N : Matrix Index Index ℂ => N a b) (actualInverse_mark C)
  rw [FixedTangent.metricInverse_eq_metric] at h
  exact h

theorem analyticAt_metricValues (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (metricValues C) x := by
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  exact analyticAt_actualMetric_entry C x hx a b

theorem analyticAt_inverseValues (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) : AnalyticAt ℂ (inverseValues C) x := by
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  exact analyticAt_actualInverse_entry C x hx h a b

/-- Properties of the explicit actual metric and inverse on the named ball.
No metric, inverse, nondegeneracy or analyticity witness is an input. -/
def MetricDomain (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℝ) : Prop :=
  AnalyticOnNhd ℂ (metricValues C) (Metric.ball 0 r) ∧
  AnalyticOnNhd ℂ (inverseValues C) (Metric.ball 0 r) ∧
  ∀ x ∈ Metric.ball (0 : Point) r,
    ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ) ∧ ‖sliceTheta C x‖ ≤ 2 ∧ ‖sliceInverse C x‖ ≤ 2 ∧
    actualMetric C x * actualInverse C x = 1 ∧ actualInverse C x * actualMetric C x = 1 ∧
    actualInverse C x = (actualMetric C x)⁻¹ ∧ (actualMetric C x).det ≠ 0 ∧
    (∀ a b, actualMetric C x a b = actualMetric C x b a) ∧
    ∀ a b, ‖actualMetric C x a b‖ ≤ entryBound ∧ ‖actualInverse C x a b‖ ≤ entryBound

theorem exists_metric_domain (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ MetricDomain C r := by
  obtain ⟨r₀,hr₀,hr₀C,_,hall⟩ := exists_slice_inverse C
  have hz : (0 : Point) ∈ Metric.ball (0 : Point) C.radius := Metric.mem_ball_self C.radius_pos
  have hsmall₀ : ‖1 - sliceTheta C 0‖ < (1 / 2 : ℝ) := by
    rw [sliceTheta_mark, sub_self, norm_zero]
    norm_num
  have hMcont := (analyticAt_metricValues C 0 hz).continuousAt.norm
  have hIcont := (analyticAt_inverseValues C 0 hz hsmall₀).continuousAt.norm
  have hMmark : ‖metricValues C 0‖ < entryBound := by
    rw [metricValues_mark]
    change ‖etaValues‖ < ‖etaValues‖ + 1
    linarith
  have hImark : ‖inverseValues C 0‖ < entryBound := by
    rw [inverseValues_mark]
    change ‖etaValues‖ < ‖etaValues‖ + 1
    linarith
  have hM : ∀ᶠ x in nhds (0 : Point), ‖metricValues C x‖ < entryBound :=
    hMcont.eventually (gt_mem_nhds hMmark)
  have hI : ∀ᶠ x in nhds (0 : Point), ‖inverseValues C x‖ < entryBound :=
    hIcont.eventually (gt_mem_nhds hImark)
  have hgood : ∀ᶠ x in nhds (0 : Point),
      ‖metricValues C x‖ < entryBound ∧ ‖inverseValues C x‖ < entryBound := by
    filter_upwards [hM,hI] with x hx hi
    exact ⟨hx,hi⟩
  obtain ⟨t,ht,hball⟩ := Metric.eventually_nhds_iff.mp hgood
  let r := min r₀ t
  have hr : 0 < r := lt_min hr₀ ht
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrC : r ≤ C.radius := hrr₀.trans hr₀C
  have hclose (x : Point) (hx : x ∈ Metric.ball 0 r) := hall x (Metric.ball_subset_ball hrr₀ hx)
  have hb (x : Point) (hx : x ∈ Metric.ball 0 r) :=
    hball ((Metric.mem_ball.mp hx).trans_le (min_le_right r₀ t))
  refine ⟨r,hr,hrC,?_,?_,?_⟩
  · intro x hx
    exact analyticAt_metricValues C x (Metric.ball_subset_ball hrC hx)
  · intro x hx
    exact analyticAt_inverseValues C x (Metric.ball_subset_ball hrC hx) (hclose x hx).1
  · intro x hx
    obtain ⟨hs,_,_,hθ,hθinv⟩ := hclose x hx
    refine ⟨hs,hθ,hθinv,actualMetric_mul_inverse C x hs,actualInverse_mul_metric C x hs,
      actualInverse_eq_ordinary C x hs,actualMetric_det_ne_zero C x hs,
      actualMetric_symmetric C x,?_⟩
    intro a b
    exact ⟨((norm_le_pi_norm (metricValues C x a) b).trans
      (norm_le_pi_norm (metricValues C x) a)).trans (hb x hx).1.le,
      ((norm_le_pi_norm (inverseValues C x a) b).trans
        (norm_le_pi_norm (inverseValues C x) a)).trans (hb x hx).2.le⟩

/-- An actual marked holomorphic nondegenerate metric and its actual inverse
are outputs from the original source. LC/Einstein/full-record and bounded-family
common domains are not claimed by this pointwise existence endpoint. -/
theorem exists_original_marked_metric (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ actualMetric C 0 = FixedTangent.metric ∧
      actualInverse C 0 = FixedTangent.metricInverse ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ MetricDomain C r := by
  obtain ⟨C,hC,hcoframe⟩ := exists_original_ten_coframe_chart R M hR hM X₀ hX₀
  exact ⟨C,hC,hcoframe,actualMetric_mark C,actualInverse_mark C,exists_metric_domain C⟩

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalMetricDomain
