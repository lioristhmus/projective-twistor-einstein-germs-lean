module

public import ProjectiveTwistorEinsteinGerms.Analysis.ConstantOperatorPathApplication
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalVerticalOperatorAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanUniformCoefficientBounds

/-!
The actual vertical native record path on one positive time disk chosen
before ALL initial records. Source R and target d.radius remain distinct
original weighted Record spaces. The same transport gives the K^4 bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalVerticalRecordPathDomain

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalCartanNativePrimitives
open OriginalSpinExponential OriginalSpinExponentialBound FullSpinBoundedParameters
open OriginalVerticalOperatorAnalytic OriginalCartanUniformCoefficientBounds
open AnalyticRadialLift ConstantOperatorPathApplication
open scoped Topology

/-- The radius depends on the fixed numeric domain/generators, not initial X. -/
theorem exists_vertical_record_path_domain {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (B : ℝ) (hB : 0 ≤ B)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
    (hd : ∀ i j, ‖D i j‖ ≤ B) (hf : ∀ i j, ‖F i j‖ ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ timeRadius B ∧
      ∃ Y : Record R × ℂ → C(Segment, Record d.radius),
      ∀ (X : Record R) (z : ℂ), ‖z‖ < δ →
        AnalyticAt ℂ Y (X, z) ∧ ‖Y (X, z)‖ ≤ d.K^4 * ‖X‖ ∧
        ∀ s : Segment, Y (X, z) s = verticalStep d D F hD hF X (((s : ℝ) : ℂ) * z) := by
  let : CompleteSpace (Record d.radius) := record_complete d.radius
  let T : ℂ → Record R →L[ℂ] Record d.radius := verticalOperator d D F hD hF
  have hT : AnalyticAt ℂ T 0 := verticalOperator_analyticAt_zero d hstrict D F hD hF
  obtain ⟨r, hr, S, hS, hvalues⟩ := exists_scalar_operator_path T hT
  let δ : ℝ := min r (timeRadius B)
  have hδ : 0 < δ := lt_min hr (timeRadius_pos B hB)
  let Y : Record R × ℂ → C(Segment, Record d.radius) := fun y => applyPath (S y.2) y.1
  refine ⟨δ, hδ, min_le_right _ _, Y, ?_⟩
  intro X z hz
  have hzS : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_le (min_le_left _ _)
  have hentry (s : Segment) : EntriesBound
      (spinExp D F hD hF (((s : ℝ) : ℂ) * z)) 2 :=
    spinExp_entries_bound B hB D F hD hF hd hf _
      ((segment_time_norm_le s z).trans (hz.le.trans (min_le_right _ _)))
  have hY : AnalyticAt ℂ Y (X, z) :=
    analyticAt_applyPath (fun y : Record R × ℂ => S y.2) (fun y => y.1) (X, z)
      ((hS z hzS).comp analyticAt_snd) analyticAt_fst
  refine ⟨hY, ?_, ?_⟩
  · apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg X))).mpr
    intro s
    change ‖S z s X‖ ≤ d.K^4 * ‖X‖
    rw [hvalues z hzS s]
    exact ((T (((s : ℝ) : ℂ) * z)).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right
        (verticalOperator_norm_le d hstrict D F hD hF _ (hentry s)) (norm_nonneg X))
  · intro s
    change S z s X = _
    rw [hvalues z hzS s]
    exact verticalOperator_apply d hstrict D F hD hF _ (hentry s) X

end ProjectiveTwistorEinsteinGerms.OriginalVerticalRecordPathDomain
