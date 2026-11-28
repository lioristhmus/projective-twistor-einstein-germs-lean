module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFlowUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalShiftedFlowUniqueness

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalHorizontalField ActualOriginalFieldUniformTail
open ActualRecordNonlinearMajorantSum OriginalRadiusLossBanachFlow OriginalAnalyticFlowUniqueness
open scoped Topology

/-- Time translation preserves the ORIGINAL autonomous restricted equation.
Uniqueness compares physical families at different radii on an actual positive disk. -/
theorem shifted_radius_loss_family_unique (u t v s d : ℝ) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hut : u < t) (huv : u < v) (hd : 0 < d) (Y : ℂ → Record t) (Z : ℂ → Record v)
    (a : EuclideanSpace ℂ Index) (sigma : ℂ)
    (hshift : ∀ w : ℂ, ‖w‖ < d → ‖sigma+w‖ < s)
    (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 s)) (hZ : AnalyticOnNhd ℂ Z (Metric.ball 0 d))
    (hinitial : toFamily t (Y sigma) = toFamily v (Z 0))
    (hThetaY : ∀ z : ℂ, ‖z‖ < s → theta groupedB u ‖Y z‖ < 1)
    (hThetaZ : ∀ z : ℂ, ‖z‖ < d → theta groupedB u ‖Z z‖ < 1)
    (hDY : ∀ z : ℂ, ‖z‖ < s → HasDerivAt (fun w => restriction u t hu ht hut.le (Y w))
      (horizontalRecord u t hu ht hut (Y z) a) z)
    (hDZ : ∀ z : ℂ, ‖z‖ < d → HasDerivAt (fun w => restriction u v hu hv huv.le (Z w))
      (horizontalRecord u v hu hv huv (Z z) a) z) :
    ∀ tau : ℂ, ‖tau‖ < d → toFamily t (Y (sigma+tau)) = toFamily v (Z tau) := by
  let W : ℂ → Record t := fun w => Y (sigma+w)
  have hnorm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) d) : ‖z‖ < d := by
    simpa only [Metric.mem_ball,dist_zero_right] using! hz
  have hW : AnalyticOnNhd ℂ W (Metric.ball 0 d) := by
    intro z hz
    have hinside : sigma+z ∈ Metric.ball (0 : ℂ) s := by
      simpa only [Metric.mem_ball,dist_zero_right] using! hshift z (hnorm hz)
    exact (hY (sigma+z) hinside).comp (analyticAt_const.add analyticAt_id)
  have hDW (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) d) :
      HasDerivAt (fun w => restriction u t hu ht hut.le (W w))
        (horizontalRecord u t hu ht hut (W z) a) z := by
    have hadd : HasDerivAt (fun w : ℂ => sigma+w) 1 z := by
      simpa only [zero_add,Pi.add_apply,id_eq] using! (hasDerivAt_const z sigma).add (hasDerivAt_id z)
    have hh := hDY (sigma+z) (hshift z (hnorm hz))
    simpa only [W,Function.comp_def,one_smul] using hh.scomp z hadd
  have hfamily := radius_loss_family_unique_on u t v hu ht hv hut huv W Z a (Metric.ball 0 d)
    Metric.isOpen_ball (convex_ball (0 : ℂ) d).isPreconnected (by simpa using hd) hW hZ
    (by simpa only [W,add_zero] using hinitial)
    (fun z hz => hThetaY (sigma+z) (hshift z (hnorm hz)))
    (fun z hz => hThetaZ z (hnorm hz)) hDW (fun z hz => hDZ z (hnorm hz))
  intro tau htau
  exact hfamily (by simpa only [Metric.mem_ball,dist_zero_right] using! htau)

end ProjectiveTwistorEinsteinGerms.OriginalShiftedFlowUniqueness
