module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalPolynomialCurveGenerator
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticGeneratorUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalAnalyticFlowUniqueness

open FixedTangent Spinor HighestCurvature FiniteCurvature OriginalRecordPointHorizontal
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds ActualGroupedAnalyticRecordSpace
open ActualRecordOriginalField
open ActualOriginalLeadingFamily ActualOriginalHorizontalField ActualOriginalFieldUniformTail
open ActualRecordNonlinearMajorantSum OriginalRecordPolynomialSums OriginalRadiusLossBanachFlow
open OriginalPolynomialCurveGenerator AnalyticGeneratorUniqueness OriginalJointRecordSeries OriginalJointAnalyticFlow
open scoped Topology

/-- Compare physical families at DIFFERENT input radii through one common lower radius.
All native polynomial observations are extended to U before taking their joint separation. -/
theorem radius_loss_family_unique_on (u t v : ℝ) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hut : u < t) (huv : u < v) (Y : ℂ → Record t) (Z : ℂ → Record v)
    (a : EuclideanSpace ℂ Index) (U : Set ℂ) (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hzero : (0 : ℂ) ∈ U) (hY : AnalyticOnNhd ℂ Y U) (hZ : AnalyticOnNhd ℂ Z U)
    (hinitial : toFamily t (Y 0) = toFamily v (Z 0))
    (hThetaY : ∀ z, z ∈ U → theta groupedB u ‖Y z‖ < 1)
    (hThetaZ : ∀ z, z ∈ U → theta groupedB u ‖Z z‖ < 1)
    (hDY : ∀ z, z ∈ U → HasDerivAt (fun w => restriction u t hu ht hut.le (Y w))
      (horizontalRecord u t hu ht hut (Y z) a) z)
    (hDZ : ∀ z, z ∈ U → HasDerivAt (fun w => restriction u v hu hv huv.le (Z w))
      (horizontalRecord u v hu hv huv (Z z) a) z) :
    Set.EqOn (fun z => toFamily t (Y z)) (fun z => toFamily v (Z z)) U := by
  let D : RecordPolynomial → RecordPolynomial := fun P => HPoint (tangentPoint a) P
  have hpinitial (P : RecordPolynomial) : curveEvaluation t Y P 0 = curveEvaluation v Z P 0 :=
    congrArg (fun F : Family => recordEvaluation (freeFields F) (scalarField F) P) hinitial
  have hpoly := analytic_generator_family_unique D (curveEvaluation t Y) (curveEvaluation v Z)
    U hU hconnected hzero
    (fun P z hz => curveEvaluation_analyticAt t Y z (hY z hz) P)
    (fun P z hz => curveEvaluation_analyticAt v Z z (hZ z hz) P)
    (fun P z hz => curve_polynomial_hasDerivAt u t hu ht hut Y a z (hThetaY z hz) (hDY z hz) P)
    (fun P z hz => curve_polynomial_hasDerivAt u v hu hv huv Z a z (hThetaZ z hz) (hDZ z hz) P)
    hpinitial
  intro z hz
  have hobs (x : RecordVariable) : variableObservation t x (Y z) = variableObservation v x (Z z) := by
    have hh := hpoly (MvPolynomial.X x) hz
    simpa only [curveEvaluation_X] using hh
  have hrestricted : restriction u t hu ht hut.le (Y z) = restriction u v hu hv huv.le (Z z) := by
    apply record_eq_of_observations u hu
    intro x
    have hl := congrArg (fun L => L (Y z)) (observation_restriction u t hu ht hut.le x)
    have hr := congrArg (fun L => L (Z z)) (observation_restriction u v hu hv huv.le x)
    exact hl.trans ((hobs x).trans hr.symm)
  have hfamily := congrArg (toFamily u) hrestricted
  simpa only [restriction_toFamily] using hfamily

/-- The CONSTRUCTED actual initialized flow is unique on its common positive original domain. -/
theorem original_initialized_jointSum_unique (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t u : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hut : u < t), t < R ∧
      ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
        ∀ Y : ℂ → Record t, AnalyticOnNhd ℂ Y (Metric.ball 0 s) →
          toFamily t (Y 0) = toFamily R X →
          (∀ z : ℂ, ‖z‖ < s → theta groupedB u ‖Y z‖ < 1 ∧
            HasDerivAt (fun w => restriction u t hu ht hut.le (Y w))
              (horizontalRecord u t hu ht hut (Y z) a) z) →
          ∀ z : ℂ, ‖z‖ < s → Y z = jointSum R t ((X,a),z) := by
  obtain ⟨s,t,u,hs,ht,hu,hut,htR,hflow⟩ := original_common_joint_analytic_radius_loss_flow A M R hA hM hR
  refine ⟨s,t,u,hs,ht,hu,hut,htR,?_⟩
  intro X a hX ha Y hY hYinitial hYdata
  obtain ⟨hZinitial,hZdata⟩ := hflow X a hX ha
  let Z : ℂ → Record t := fun z => jointSum R t ((X,a),z)
  have hinit : toFamily t (Y 0) = toFamily t (Z 0) := by
    have hh : toFamily t (Z 0) = toFamily R X := by
      simpa only [restriction_toFamily,Z] using hZinitial
    exact hYinitial.trans hh.symm
  have hnorm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) s) : ‖z‖ < s := by
    simpa only [Metric.mem_ball,dist_zero_right] using! hz
  have hZ : AnalyticOnNhd ℂ Z (Metric.ball 0 s) := by
    intro z hz
    have hparam : AnalyticAt ℂ (fun w : ℂ => ((X,a),w)) z := analyticAt_const.prod analyticAt_id
    exact ((hZdata z (hnorm hz)).1).comp hparam
  have hfamily := radius_loss_family_unique_on u t t hu ht ht hut hut Y Z a (Metric.ball 0 s)
    Metric.isOpen_ball (convex_ball (0 : ℂ) s).isPreconnected (by simpa using hs) hY hZ hinit
    (fun z hz => (hYdata z (hnorm hz)).1) (fun z hz => (hZdata z (hnorm hz)).2.1)
    (fun z hz => (hYdata z (hnorm hz)).2) (fun z hz => (hZdata z (hnorm hz)).2.2)
  intro z hz
  apply toFamily_injective t ht
  exact hfamily (by simpa only [Metric.mem_ball,dist_zero_right] using! hz)

end ProjectiveTwistorEinsteinGerms.OriginalAnalyticFlowUniqueness
