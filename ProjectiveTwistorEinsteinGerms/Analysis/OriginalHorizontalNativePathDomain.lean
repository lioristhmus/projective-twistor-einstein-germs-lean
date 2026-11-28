module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalDomainCap
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalSummablePathDomain

/-!
Choose one genuine strict normal native StepDomain and a uniformly analytic
horizontal record path at its EXACT output radius. The original Record R
input is retained. Actual summability, contracting target restriction and the
literal jointSum identity close the previously separate radius choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalNativePathDomain

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open ActualGroupedAnalyticRecordSpace OriginalRadiusLossBanachFlow
open OriginalJointRecordSeries OriginalFiniteSeriesInputs OriginalFlowRadiusCoherence
open OriginalFiniteStepDomains OriginalNormalFiniteDomains OriginalNormalDomainCap
open OriginalHorizontalSummablePathDomain OriginalJointCoefficientPathDomain
open OriginalCartanUniformCoefficientBounds AnalyticRadialLift

/-- Numeric domain, time, path and mass bound precede all original X/a.
The original initialized native horizontal map is used at exactly d.radius. -/
theorem exists_horizontal_native_path_domain (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ d : StepDomain B A M R, d.radius * d.K^2 < R ∧ Normal d ∧
      ∃ δ C : ℝ, 0 < δ ∧ δ ≤ d.time ∧ 0 ≤ C ∧
        ∃ L : Parameter R → C(Segment, Record d.radius),
        ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
        ∀ y ∈ Metric.ball ((X, a), (0 : ℂ)) δ,
          AnalyticAt ℂ L y ∧ ‖L y‖ ≤ C ∧
          (∀ n : Fin 10, AnalyticAt ℂ (fun w => coefficientPath d.radius n (L w)) y) ∧
          ∀ s : Segment,
            L y s = jointSum R d.radius (y.1, ((s : ℝ) : ℂ) * y.2) ∧
            Summable (fun v => jointTerm R d.radius v (y.1, ((s : ℝ) : ℂ) * y.2)) := by
  obtain ⟨S, t, ε, C, hS, ht, _htR, hε, hC, L₀, hall⟩ :=
    exists_common_summable_bounded_path_domain A M R hA hM hR
  obtain ⟨d, hd, hn, hdt⟩ :=
    exists_normal_strict_stepDomain_below B A M R t hB hA hM hR ht
  let T : Record t →L[ℂ] Record d.radius := restriction d.radius t d.radius_pos ht hdt.le
  let L : Parameter R → C(Segment, Record d.radius) := fun y => postcomposePath T (L₀ y)
  let δ : ℝ := min ε d.time
  have hδ : 0 < δ := lt_min hε d.time_pos
  refine ⟨d, hd, hn, δ, C, hδ, min_le_right _ _, hC, L, ?_⟩
  intro X a hX ha y hy
  have hyε : y ∈ Metric.ball ((X, a), (0 : ℂ)) ε :=
    Metric.ball_subset_ball (min_le_left ε d.time) hy
  obtain ⟨hL₀, hLC, _hcoeff, hvalues⟩ := hall ((X, a), 0) hX ha
    (by simpa only [norm_zero] using (half_pos hS).le) y hyε
  have hL : AnalyticAt ℂ L y :=
    ((postcomposePath T).analyticAt (L₀ y)).comp (f := L₀) hL₀
  have hbound : ‖L y‖ ≤ C := by
    apply (ContinuousMap.norm_le _ hC).mpr
    intro s
    change ‖T (L₀ y s)‖ ≤ C
    exact (restrict_norm_le d.radius t d.radius_pos ht hdt.le (L₀ y s)).trans
      (((L₀ y).norm_coe_le_norm s).trans hLC)
  refine ⟨hL, hbound, ?_, ?_⟩
  · intro n
    exact (coefficientPath_analyticAt d.radius n (L y)).comp (f := L) hL
  · intro s
    have hs := (hvalues s).2
    refine ⟨?_, ?_⟩
    · change T (L₀ y s) = _
      rw [(hvalues s).1]
      exact jointSum_target_restriction R t d.radius ht d.radius_pos hdt.le _ hs
    · exact (joint_hasSum_target_restriction R t d.radius ht d.radius_pos hdt.le
        _ _ hs.hasSum).summable

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalNativePathDomain
