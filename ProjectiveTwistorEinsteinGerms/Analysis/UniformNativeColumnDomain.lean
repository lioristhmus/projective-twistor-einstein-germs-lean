module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformColumnFundamental

/-!
A reusable quantitative endpoint construction on a supplied common domain of
actual bounded record paths. The base space is arbitrary, so previous records
and previous columns may vary independently with the coordinate parameter.
The original wrapper must CONSTRUCT this path/domain data before all inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformNativeColumnDomain

open FixedTangent PlaneWaves FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 OriginalCartanUniformCoefficientBounds
open OriginalJointCoefficientPathDomain ActualVolterraUniformBounds
open AnalyticRadialLift AnalyticVolterraPath AnalyticVolterraCommonBall
open UniformVolterraEndpointOperator UniformVolterraEndpointODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def fundamental {R : ℝ} (L : E × ℂ → C(Segment, Record R))
    (n : Fin 10) (y : E × ℂ) : Column →L[ℂ] Column :=
  endpointOperator (coefficientPath R n (L y)) y.2

/-- One smaller numerical radius and coefficient budget precede every center,
label and initial column. The supplied path and its actual values are retained. -/
theorem exists_common_fundamental_ball (R δ₀ C₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hC₀ : 0 ≤ C₀) (centers : Set E)
    (f : E × ℂ → Record R) (L : E × ℂ → C(Segment, Record R))
    (hdata : ∀ q₀ ∈ centers, ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) δ₀,
      AnalyticAt ℂ L y ∧ ‖L y‖ ≤ C₀ ∧
      ∀ s : Segment, L y s = f (y.1, ((s : ℝ) : ℂ) * y.2)) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 ≤ K ∧
      ∀ q₀ ∈ centers, ∀ n : Fin 10,
        AnalyticOnNhd ℂ (fundamental L n) (Metric.ball (q₀, (0 : ℂ)) δ) ∧
        ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) δ,
          ‖fundamental L n y‖ ≤ 2 ∧
          ‖fundamental L n y - ContinuousLinearMap.id ℂ Column‖ ≤ 2 * ‖y.2‖ * K ∧
          ∀ b : E → Column, AnalyticAt ℂ b y.1 →
            AnalyticAt ℂ (fun w => fundamental L n w (b w.1)) y ∧
            fundamental L n (y.1, 0) (b y.1) = b y.1 ∧
            HasDerivAt (fun z : ℂ => fundamental L n (y.1, z) (b y.1))
              (-(coefficientOperator n (evaluation R (f y))
                (fundamental L n y (b y.1)))) y.2 ∧
            ‖fundamental L n y (b y.1)‖ ≤ 2 * ‖b y.1‖ ∧
            ‖fundamental L n y (b y.1) - b y.1‖ ≤ 2 * ‖y.2‖ * K * ‖b y.1‖ := by
  obtain ⟨K, hK, htime, hb⟩ := uniform_original_column_path_bounds R C₀ hC₀
  let δ : ℝ := min δ₀ (commonTime K)
  have hδ : 0 < δ := lt_min hδ₀ htime
  refine ⟨δ, K, hδ, min_le_left _ _, hK, ?_⟩
  intro q₀ hq₀ n
  let B : E × ℂ → Column →L[ℂ] Column := fun y => coefficientOperator n (evaluation R (f y))
  let C : E × ℂ → C(Segment, Column →L[ℂ] Column) := fun y => coefficientPath R n (L y)
  have hsmall (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :=
    hdata q₀ hq₀ y (Metric.ball_subset_ball (min_le_left δ₀ (commonTime K)) hy)
  have hyt (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :
      ‖y.2‖ ≤ commonTime K := by
    have hd : ‖y - (q₀, (0 : ℂ))‖ < δ := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hy
    have hp : ‖y.2‖ ≤ ‖y - (q₀, (0 : ℂ))‖ := by
      rw [← sub_zero y.2]
      exact norm_snd_le (y - (q₀, (0 : ℂ)))
    exact hp.trans (hd.le.trans (min_le_right _ _))
  have hbounds (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :=
    hb n (L y) (fun s => ((L y).norm_coe_le_norm s).trans (hsmall y hy).2.1)
      y.2 (hyt y hy)
  have hC : AnalyticOnNhd ℂ C (Metric.ball (q₀, (0 : ℂ)) δ) := by
    intro y hy
    exact (coefficientPath_analyticAt R n (L y)).comp (f := L) (hsmall y hy).1
  have hn (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :
      ‖operator (C y) y.2‖ < 1 :=
    ((hbounds y hy 0).1).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hactual (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ)
      (s : Segment) : C y s = B (timeScale s y) := by
    change coefficientOperator n (evaluation R (L y s)) =
      coefficientOperator n (evaluation R (f (y.1, ((s : ℝ) : ℂ) * y.2)))
    rw [(hsmall y hy).2.2 s]
  have hP : AnalyticOnNhd ℂ (fundamental L n) (Metric.ball (q₀, (0 : ℂ)) δ) := by
    intro y hy
    exact analyticAt_endpointOperator C (fun y => y.2) y (hC y hy) analyticAt_snd (hn y hy)
  refine ⟨hP, ?_⟩
  intro y hy
  have hnorm : ‖fundamental L n y‖ ≤ 2 :=
    endpointOperator_norm_le_two (C y) y.2 (hbounds y hy 0).1
  have hdev : ‖fundamental L n y - ContinuousLinearMap.id ℂ Column‖ ≤ 2 * ‖y.2‖ * K := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)) hK)
    intro v
    change ‖(solution (C y) y.2 v - ContinuousMap.const Segment v) oneSegment‖ ≤ _
    exact ((solution (C y) y.2 v - ContinuousMap.const Segment v).norm_coe_le_norm oneSegment).trans
      (hbounds y hy v).2.2.2
  refine ⟨hnorm, hdev, ?_⟩
  intro b hb₀
  have hinit : fundamental L n (y.1, 0) (b y.1) = b y.1 := by
    change endpointOperator (coefficientPath R n (L (y.1, 0))) 0 (b y.1) = _
    rw [endpointOperator_zero]
    rfl
  refine ⟨analyticAt_variable_endpoint C (fun y => y.2) (fun w => b w.1) y
    (hC y hy) analyticAt_snd (hb₀.comp analyticAt_fst) (hn y hy), hinit,
    variable_initial_hasDerivAt B C q₀ δ hδ hC hactual hn b y hy, ?_, ?_⟩
  · exact ((fundamental L n y).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · change ‖(fundamental L n y - ContinuousLinearMap.id ℂ Column) (b y.1)‖ ≤ _
    exact ((fundamental L n y - ContinuousLinearMap.id ℂ Column).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hdev (norm_nonneg _))

end ProjectiveTwistorEinsteinGerms.UniformNativeColumnDomain
