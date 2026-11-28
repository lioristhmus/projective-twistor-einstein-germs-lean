module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalLeadingAnalytic
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQRecursion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalHorizontalField

open FixedTangent Spinor PlaneWaves HighestCurvature FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordPolynomialIdentities
open OriginalHorizontalQRecursion NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualAnalyticQSeries
open ActualQSeriesOriginalIdentification ActualRecordNonlinearMajorantSum ActualOriginalFieldUniformTail
open ActualOriginalFiniteFieldAnalytic ActualOriginalLeadingFamily ActualOriginalLeadingAnalytic
open ActualOriginalQPowerSeries
open scoped BigOperators

/-- Native plus component of the coefficient-ONE highest-input insertion. -/
theorem leadingFamily_positive_component (F : Family) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : OrderedSpencerLinear.Coordinates (r+4) r) :
    mixedComponent ℂ (r+4) r k.1 k.2 (leadingFamily a F r).1.1 =
      recordEvaluation (freeFields F) (scalarField F) (leadingPoint (tangentPoint a) r (0,k)) := by
  change mixedComponent ℂ (r+4) r k.1 k.2
    (insertPlusPoint (tangentPoint a) r (freeFields F (r+1)).1) = _
  unfold insertPlusPoint leadingPoint
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro h _hh
  rw [leading_plus_actual_input]

/-- Native minus order is retained;only its compact ProjectionRow lookup is reversed. -/
theorem leadingFamily_negative_component (F : Family) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : OrderedSpencerLinear.Coordinates r (r+4)) :
    mixedComponent ℂ r (r+4) k.1 k.2 (leadingFamily a F r).1.2 =
      recordEvaluation (freeFields F) (scalarField F) (leadingPoint (tangentPoint a) r (1,(k.2,k.1))) := by
  change mixedComponent ℂ r (r+4) k.1 k.2
    (insertMinusPoint (tangentPoint a) r (freeFields F (r+1)).2) = _
  unfold insertMinusPoint leadingPoint
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro h _hh
  rw [leading_minus_actual_input]

def originalFullField (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) : Family :=
  leadingFamily a (toFamily R X)+originalField R X a

theorem originalFullField_positive_generator (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : OrderedSpencerLinear.Coordinates (r+4) r) :
    mixedComponent ℂ (r+4) r k.1 k.2 (originalFullField R X a r).1.1 =
      recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
        (HPoint (tangentPoint a) (originalRecordVariable r (0,k))) := by
  change mixedComponent ℂ (r+4) r k.1 k.2
    ((leadingFamily a (toFamily R X) r).1.1+(originalField R X a r).1.1) = _
  rw [map_add,leadingFamily_positive_component,originalField_positive_component,
    (HPoint_generator (tangentPoint a) r (0,k)).1,map_add]
  have ha : (fun h : Index => a h) =
      _root_.ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingFamily.tangentPoint a := rfl
  exact congrArg (fun b : Point =>
    recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
      (leadingPoint (tangentPoint a) r (0,k)) +
    recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
      (QPoint b r (0,k))) ha

theorem originalFullField_negative_generator (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : OrderedSpencerLinear.Coordinates r (r+4)) :
    mixedComponent ℂ r (r+4) k.1 k.2 (originalFullField R X a r).1.2 =
      recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
        (HPoint (tangentPoint a) (originalRecordVariable r (1,(k.2,k.1)))) := by
  change mixedComponent ℂ r (r+4) k.1 k.2
    ((leadingFamily a (toFamily R X) r).1.2+(originalField R X a r).1.2) = _
  rw [map_add,leadingFamily_negative_component,originalField_negative_component,
    (HPoint_generator (tangentPoint a) r (1,(k.2,k.1))).1,map_add]
  have ha : (fun h : Index => a h) =
      _root_.ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingFamily.tangentPoint a := rfl
  exact congrArg (fun b : Point =>
    recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
      (leadingPoint (tangentPoint a) r (1,(k.2,k.1))) +
    recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
      (QPoint b r (1,(k.2,k.1)))) ha

theorem originalFullField_scalar_zero (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (r : ℕ) :
    (originalFullField R X a r).2 = 0 := by
  change (leadingFamily a (toFamily R X) r).2+(originalField R X a r).2 = 0
  rw [leadingFamily_scalar_zero,originalField_scalar_zero,add_zero]

theorem HPoint_cosmological_zero (a : EuclideanSpace ℂ Index) :
    HPoint (tangentPoint a) cosmologicalVariable = 0 := by
  simp only [HPoint,_root_.sum_apply,Derivation.smul_apply,HRecord_cosmologicalVariable,
    smul_zero,Finset.sum_const_zero]

/-- The actual radius-loss Banach lift of the full ORIGINAL horizontal field. -/
def horizontalRecord (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) : Record s :=
  leadingRecord s R hs hR hsR X a+QSeries s R X a

theorem horizontalRecord_toFamily (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    toFamily s (horizontalRecord s R hs hR hsR X a) = originalFullField R X a := by
  unfold horizontalRecord originalFullField
  rw [toFamily_add,leadingRecord_toFamily,QSeries_originalField s R hs hR hsR X a ht]

theorem originalFullField_summable (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    SummableFamily s (originalFullField R X a) := by
  rw [← horizontalRecord_toFamily s R hs hR hsR X a ht]
  exact toFamily_summable s hs _

theorem originalFullField_norm_exact (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    familyNorm s (originalFullField R X a) = ‖horizontalRecord s R hs hR hsR X a‖ := by
  rw [norm_eq_original s hs,horizontalRecord_toFamily s R hs hR hsR X a ht]

theorem horizontalRecord_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    ‖horizontalRecord s R hs hR hsR X a‖ ≤ ‖a‖*(‖X‖/(R-s)+
      nonlinearBudget groupedA groupedB s R ‖X‖) := by
  calc
    _ ≤ ‖leadingRecord s R hs hR hsR X a‖+‖QSeries s R X a‖ := norm_add_le _ _
    _ ≤ (‖a‖/(R-s))*‖X‖+
        nonlinearBudget groupedA groupedB s R ‖X‖*‖a‖ :=
      add_le_add (leadingRecord_norm_bound s R hs hR hsR X a) (QSeries_norm_bound s R hs.le hR hsR X a ht)
    _ = _ := by ring

theorem horizontalRecord_uniform_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (M : ℝ) (hX : ‖X‖ ≤ M)
    (ht : theta groupedB s M < 1) :
    ‖horizontalRecord s R hs hR hsR X a‖ ≤ ‖a‖*(M/(R-s)+
      nonlinearBudget groupedA groupedB s R M) := by
  refine (horizontalRecord_norm_bound s R hs hR hsR X a ((theta_mono_mass s ‖X‖ M hX).trans_lt ht)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hX (sub_pos.mpr hsR).le)
      (nonlinearBudget_mono_mass s R ‖X‖ M hs.le hR hsR (norm_nonneg X) hX ht)) (norm_nonneg a)

theorem horizontalRecord_analyticAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index => horizontalRecord s R hs hR hsR q.1 q.2) p :=
  (leadingRecord_analyticAt s R hs hR hsR p).add (QSeries_analyticAt s R hs hR hsR p hp)

theorem horizontalRecord_analyticOnNhd (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    AnalyticOnNhd ℂ (fun q : Record R × EuclideanSpace ℂ Index => horizontalRecord s R hs hR hsR q.1 q.2)
      (strictDomain s R) := fun p hp => horizontalRecord_analyticAt s R hs hR hsR p hp

theorem originalFullField_analytic_lift (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    toFamily s (horizontalRecord s R hs hR hsR p.1 p.2) = originalFullField R p.1 p.2 ∧
      familyNorm s (originalFullField R p.1 p.2) = ‖horizontalRecord s R hs hR hsR p.1 p.2‖ ∧
      AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index => horizontalRecord s R hs hR hsR q.1 q.2) p :=
  ⟨horizontalRecord_toFamily s R hs hR hsR p.1 p.2 hp,
    originalFullField_norm_exact s R hs hR hsR p.1 p.2 hp,horizontalRecord_analyticAt s R hs hR hsR p hp⟩

end ProjectiveTwistorEinsteinGerms.ActualOriginalHorizontalField
end
