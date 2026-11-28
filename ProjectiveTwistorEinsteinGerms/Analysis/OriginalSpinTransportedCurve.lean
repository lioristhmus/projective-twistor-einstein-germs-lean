module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinHorizontalRecordCovariance
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFlowUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinTransportedCurve

open FixedTangent Spinor FullSpinGroup NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualRecordNonlinearMajorantSum ActualOriginalFieldUniformTail
open ActualOriginalHorizontalField OriginalRadiusLossBanachFlow OriginalAnalyticFlowUniqueness
open FiniteSpinRecordAction FullSpinRecordCompatibility OriginalSpinLeadingRecordCovariance
open OriginalSpinHorizontalRecordCovariance

/-- Exact CLM square through the SAME physical decoder;all four radii remain explicit. -/
theorem restriction_transport_commute (g : Spin) (t q p u K J : ℝ)
    (h : Admissible g t q K) (hp : 0 < p) (hpt : p < t)
    (hu : 0 < u) (huq : u < q) (h' : Admissible g p u J) :
    (restriction u q hu h.2.1 huq.le).comp (transport g t q K h) =
      (transport g p u J h').comp (restriction p t hp h.1 hpt.le) := by
  apply ContinuousLinearMap.ext
  intro X
  apply record_toFamily_injective u hu
  simp only [ContinuousLinearMap.comp_apply,restriction_toFamily,transport_toFamily]

/-- Differentiate the ORIGINAL curve only at lower radius p,then transport to u.
No derivative in its parent radius t is assumed. -/
theorem transported_hasDerivAt (g : Spin) (t q p u K J : ℝ)
    (h : Admissible g t q K) (hp : 0 < p) (hpt : p < t)
    (hu : 0 < u) (huq : u < q) (h' : Admissible g p u J)
    (Y : ℂ → Record t) (a : EuclideanSpace ℂ Index) (z : ℂ)
    (hThetaY : theta groupedB p ‖Y z‖ < 1)
    (hThetaTransport : theta groupedB u ‖transport g t q K h (Y z)‖ < 1)
    (hDY : HasDerivAt (fun w => restriction p t hp h.1 hpt.le (Y w))
      (horizontalRecord p t hp h.1 hpt (Y z) a) z) :
    HasDerivAt (fun w => restriction u q hu h.2.1 huq.le (transport g t q K h (Y w)))
      (horizontalRecord u q hu h.2.1 huq (transport g t q K h (Y z))
        (directionAction g a)) z := by
  have he : (fun w => restriction u q hu h.2.1 huq.le (transport g t q K h (Y w))) =
      fun w => transport g p u J h' (restriction p t hp h.1 hpt.le (Y w)) := by
    funext w
    exact congrArg (fun L : Record t →L[ℂ] Record u => L (Y w))
      (restriction_transport_commute g t q p u K J h hp hpt hu huq h')
  rw [he,horizontalRecord_transport g t q p u K J h hp hpt hu huq h' (Y z) a
    hThetaY hThetaTransport]
  exact ((transport g p u J h').hasFDerivAt
    (x := restriction p t hp h.1 hpt.le (Y z))).comp_hasDerivAt z hDY

theorem transported_analyticOnNhd (g : Spin) (t q K : ℝ) (h : Admissible g t q K)
    (Y : ℂ → Record t) (U : Set ℂ) (hY : AnalyticOnNhd ℂ Y U) :
    AnalyticOnNhd ℂ (fun z => transport g t q K h (Y z)) U := by
  intro z hz
  exact ((transport g t q K h).analyticAt (Y z)).comp (hY z hz)

theorem transported_norm_le (g : Spin) (t q K : ℝ) (h : Admissible g t q K)
    (X : Record t) (C : ℝ) (hX : ‖X‖ ≤ C) :
    ‖transport g t q K h X‖ ≤ K^4*C := by
  calc
    _ ≤ ‖transport g t q K h‖ * ‖X‖ := (transport g t q K h).le_opNorm X
    _ ≤ K^4*‖X‖ := mul_le_mul_of_nonneg_right (transport_norm_bound g t q K h) (norm_nonneg X)
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (pow_nonneg (zero_le_one.trans h.2.2.1) 4)

/-- Genuine different-radius uniqueness for the transported original curve.
The later uniform-flow theorem supplies these numerical domains and actual jointSum curves. -/
theorem transported_family_unique_on (g : Spin) (t q p u v K J : ℝ)
    (h : Admissible g t q K) (hp : 0 < p) (hpt : p < t)
    (hu : 0 < u) (huq : u < q) (hv : 0 < v) (huv : u < v)
    (h' : Admissible g p u J) (Y : ℂ → Record t) (Z : ℂ → Record v)
    (a : EuclideanSpace ℂ Index) (U : Set ℂ) (hU : IsOpen U)
    (hconnected : IsPreconnected U) (hzero : (0 : ℂ) ∈ U)
    (hY : AnalyticOnNhd ℂ Y U) (hZ : AnalyticOnNhd ℂ Z U)
    (hinitial : familyAction g (toFamily t (Y 0)) = toFamily v (Z 0))
    (hThetaY : ∀ z, z ∈ U → theta groupedB p ‖Y z‖ < 1)
    (hThetaTransport : ∀ z, z ∈ U → theta groupedB u ‖transport g t q K h (Y z)‖ < 1)
    (hThetaZ : ∀ z, z ∈ U → theta groupedB u ‖Z z‖ < 1)
    (hDY : ∀ z, z ∈ U → HasDerivAt (fun w => restriction p t hp h.1 hpt.le (Y w))
      (horizontalRecord p t hp h.1 hpt (Y z) a) z)
    (hDZ : ∀ z, z ∈ U → HasDerivAt (fun w => restriction u v hu hv huv.le (Z w))
      (horizontalRecord u v hu hv huv (Z z) (directionAction g a)) z) :
    Set.EqOn (fun z => familyAction g (toFamily t (Y z))) (fun z => toFamily v (Z z)) U := by
  have hh := radius_loss_family_unique_on u q v hu h.2.1 hv huq huv
    (fun z => transport g t q K h (Y z)) Z (directionAction g a) U hU hconnected hzero
    (transported_analyticOnNhd g t q K h Y U hY) hZ
    ((transport_toFamily g t q K h (Y 0)).trans hinitial)
    hThetaTransport hThetaZ
    (fun z hz => transported_hasDerivAt g t q p u K J h hp hpt hu huq h' Y a z
      (hThetaY z hz) (hThetaTransport z hz) (hDY z hz)) hDZ
  intro z hz
  exact (transport_toFamily g t q K h (Y z)).symm.trans (hh hz)

end ProjectiveTwistorEinsteinGerms.OriginalSpinTransportedCurve
