module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointInputAnalytic

/-!
The EXISTING radial lift on its supplied series ball, with no unspecified
shrinking. Original bounded inputs retain a uniform normalized boundary
margin; genuine CLM norm control returns a common ORIGINAL parameter radius.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformRadialPathDomain

open AnalyticRadialLift OriginalJointInputAnalytic ActualGroupedAnalyticRecordSpace
open OriginalJointRecordSeries OriginalFiniteSeriesInputs
open scoped Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem liftedSum_analyticOnNhd (A : E × ℂ → F)
    (p : FormalMultilinearSeries ℂ (E × ℂ) F) (q₀ : E) {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall A p (q₀, 0) r) :
    AnalyticOnNhd ℂ (fun y => (liftSeries p).sum (y - (q₀, 0)))
      (Metric.eball (q₀, (0 : ℂ)) r) := by
  intro y hy
  have hy' : y - (q₀, 0) ∈ Metric.eball (0 : E × ℂ) r := by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hy
  have hpos : 0 < (liftSeries p).radius := hp.radius_pos.trans_le (radius_le_liftSeries p)
  have ha := ((liftSeries p).hasFPowerSeriesOnBall hpos).analyticAt_of_mem
    (lt_of_lt_of_le hy' (hp.r_le.trans (radius_le_liftSeries p)))
  exact ha.comp (f := fun z => z - (q₀, (0 : ℂ))) (analyticAt_id.sub analyticAt_const)

theorem liftedSum_values (A : E × ℂ → F)
    (p : FormalMultilinearSeries ℂ (E × ℂ) F) (q₀ : E) {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall A p (q₀, 0) r)
    (y : E × ℂ) (hy : y ∈ Metric.eball (q₀, (0 : ℂ)) r) (s : Segment) :
    (liftSeries p).sum (y - (q₀, 0)) s = A (y.1, ((s : ℝ) : ℂ) * y.2) := by
  apply liftedSum_apply A p q₀ hp y
  simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hy

def inputMargin (A M : ℝ) : ℝ := min (M + 1)⁻¹ (min (A + 1)⁻¹ (1 / 2))

theorem inputMargin_pos (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) : 0 < inputMargin A M := by
  exact lt_min (inv_pos.mpr (by linarith)) (lt_min (inv_pos.mpr (by linarith)) (by norm_num))

theorem normalized_input_margin (R A M S : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hS : 0 < S)
    (p : Parameter R) (hX : ‖p.1.1‖ ≤ M) (ha : ‖p.1.2‖ ≤ A) (hz : ‖p.2‖ ≤ S / 2) :
    ‖parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹ p‖ ≤ 1 - inputMargin A M := by
  have hAp : 0 < A + 1 := by linarith
  have hMp : 0 < M + 1 := by linarith
  have hμM : inputMargin A M ≤ (M+1)⁻¹ := min_le_left _ _
  have hμA : inputMargin A M ≤ (A+1)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hμhalf : inputMargin A M ≤ (1 / 2 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hxm : ‖(((M+1)⁻¹ : ℝ) : ℂ) • p.1.1‖ ≤ 1 - inputMargin A M := by
    rw [positive_inverse_scale_norm (M+1) hMp]
    calc
      _ ≤ M / (M+1) := div_le_div_of_nonneg_right hX hMp.le
      _ = 1 - (M+1)⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hμM 1
  have ham : ‖(((A+1)⁻¹ : ℝ) : ℂ) • p.1.2‖ ≤ 1 - inputMargin A M := by
    rw [positive_inverse_scale_norm (A+1) hAp]
    calc
      _ ≤ A / (A+1) := div_le_div_of_nonneg_right ha hAp.le
      _ = 1 - (A+1)⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hμA 1
  have hzm : ‖((S⁻¹ : ℝ) : ℂ) • p.2‖ ≤ 1 - inputMargin A M := by
    rw [positive_inverse_scale_norm S hS]
    have ht : ‖p.2‖ / S ≤ (1 / 2 : ℝ) := (div_le_iff₀ hS).mpr (by linarith)
    linarith
  rw [parameterScaling_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le (max_le hxm ham) hzm

theorem margin_ball_inside {G : Type*} [NormedAddCommGroup G]
    (μ : ℝ) (hμ : 0 < μ) (p : G) (hp : ‖p‖ ≤ 1 - μ)
    (q : G) (hq : q ∈ Metric.ball p (μ / 2)) : ‖q‖ < 1 := by
  have hqp : ‖q - p‖ < μ / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have ht := norm_add_le (q - p) p
  simp only [sub_add_cancel] at ht
  linarith

def originalRadius (R A M S : ℝ) : ℝ :=
  inputMargin A M / (2 * (‖parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹‖ + 1))

theorem originalRadius_pos (R A M S : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    0 < originalRadius R A M S := by
  apply div_pos (inputMargin_pos A M hA hM)
  have hn := ContinuousLinearMap.opNorm_nonneg (parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹)
  linarith

/-- Uniform ORIGINAL-parameter balls map into the same genuine unit series ball. -/
theorem original_ball_inside (R A M S : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hS : 0 < S)
    (p : Parameter R) (hX : ‖p.1.1‖ ≤ M) (ha : ‖p.1.2‖ ≤ A) (hz : ‖p.2‖ ≤ S / 2)
    (q : Parameter R) (hq : q ∈ Metric.ball p (originalRadius R A M S)) :
    ‖parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹ q‖ < 1 := by
  let L := parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹
  have hμ := inputMargin_pos A M hA hM
  apply margin_ball_inside (inputMargin A M) hμ (L p)
    (normalized_input_margin R A M S hA hM hS p hX ha hz) (L q)
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  have hdist : ‖q - p‖ < originalRadius R A M S := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hn : 0 ≤ ‖L‖ := ContinuousLinearMap.opNorm_nonneg L
  have hr : 0 < originalRadius R A M S := originalRadius_pos R A M S hA hM
  have hratio : ‖L‖ / (2 * (‖L‖ + 1)) < (1 / 2 : ℝ) :=
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  calc
    ‖L (q - p)‖ ≤ ‖L‖ * ‖q - p‖ := L.le_opNorm _
    _ ≤ ‖L‖ * originalRadius R A M S := mul_le_mul_of_nonneg_left hdist.le hn
    _ = inputMargin A M * (‖L‖ / (2 * (‖L‖ + 1))) := by unfold originalRadius L; ring
    _ < inputMargin A M / 2 := by nlinarith

end ProjectiveTwistorEinsteinGerms.UniformRadialPathDomain
