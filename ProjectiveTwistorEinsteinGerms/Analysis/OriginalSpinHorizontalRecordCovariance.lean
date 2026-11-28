module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQSpinCovariance
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalHorizontalField
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinLeadingRecordCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinHorizontalRecordCovariance

open FixedTangent Spinor PlaneWaves FullSpinGroup
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualAnalyticQSeries
open ActualQSeriesOriginalIdentification ActualRecordNonlinearMajorantSum ActualOriginalFieldUniformTail
open ActualOriginalLeadingFamily ActualOriginalHorizontalField
open FiniteSpinOriginalHilbert FiniteSpinRecordAction FullSpinRecordCompatibility
open OriginalSpinLeadingRecordCovariance SameMetricRealPrefixSpinCandidate
open OriginalHorizontalQSpinCovariance

/-- ALL native tensor components identify the SAME original grouped QPoint field. -/
theorem originalPointValue_exact (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) :
    originalPointValue r U Λ a = pairInput r
      (nonlinearValue (tangentPoint a) U Λ r).1 (nonlinearValue (tangentPoint a) U Λ r).2 := by
  apply Prod.ext
  · apply Prod.ext
    · apply mixedComponent_ext ℂ
      intro i j
      exact (originalPointValue_positive_component r U Λ a (i,j)).trans
        (nonlinearValue_plus_component (tangentPoint a) U Λ r (i,j)).symm
    · apply mixedComponent_ext ℂ
      intro i j
      exact (originalPointValue_negative_component r U Λ a (i,j)).trans
        (nonlinearValue_minus_component (tangentPoint a) U Λ r (j,i)).symm
  · rfl

/-- The ACTUAL original grouped nonlinear field,with scalar velocity zero and native order. -/
theorem originalPointValue_active (g : Spin) (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) :
    originalPointValue r (freeAction g U) Λ (directionAction g a) =
      groupedAction g r (originalPointValue r U Λ a) := by
  simp only [originalPointValue_exact,tangentPoint_directionAction,nonlinearValue_active]
  rfl

theorem freeFields_familyAction (g : Spin) (F : Family) :
    freeFields (familyAction g F) = freeAction g (freeFields F) := rfl

theorem scalarField_familyAction (g : Spin) (F : Family) :
    scalarField (familyAction g F) = scalarField F := rfl

/-- Exact same decoded analytic-record Family at the transformed positive radius. -/
theorem originalField_transport (g : Spin) (R t K : ℝ) (h : Admissible g R t K)
    (X : Record R) (a : EuclideanSpace ℂ Index) :
    originalField t (transport g R t K h X) (directionAction g a) =
      familyAction g (originalField R X a) := by
  funext r
  change originalPointValue r (freeFields (toFamily t (transport g R t K h X)))
    (scalarField (toFamily t (transport g R t K h X))) (directionAction g a) =
      groupedAction g r (originalPointValue r (freeFields (toFamily R X))
        (scalarField (toFamily R X)) a)
  rw [transport_toFamily,freeFields_familyAction,scalarField_familyAction,
    originalPointValue_active]

theorem originalFullField_transport (g : Spin) (R t K : ℝ) (h : Admissible g R t K)
    (X : Record R) (a : EuclideanSpace ℂ Index) :
    originalFullField t (transport g R t K h X) (directionAction g a) =
      familyAction g (originalFullField R X a) := by
  unfold originalFullField
  rw [transport_toFamily,leadingFamily_active,originalField_transport]
  exact ((familyAction g).map_add _ _).symm

/-- Genuine QSeries/Spin routes meet at the SAME smaller positive output radius.
Both convergence premises are the ORIGINAL strict theta conditions. -/
theorem QSeries_transport (g : Spin) (R t s u K J : ℝ)
    (h : Admissible g R t K) (hs : 0 < s) (hsR : s < R)
    (hu : 0 < u) (hut : u < t) (h' : Admissible g s u J)
    (X : Record R) (a : EuclideanSpace ℂ Index)
    (hX : theta groupedB s ‖X‖ < 1)
    (hY : theta groupedB u ‖transport g R t K h X‖ < 1) :
    QSeries u t (transport g R t K h X) (directionAction g a) =
      transport g s u J h' (QSeries s R X a) := by
  apply record_toFamily_injective u hu
  rw [QSeries_originalField u t hu h.2.1 hut _ _ hY,transport_toFamily,
    QSeries_originalField s R hs h.1 hsR X a hX]
  exact originalField_transport g R t K h X a

/-- The SAME original radius-loss Banach horizontalRecord,not a fixed-radius replacement. -/
theorem horizontalRecord_transport (g : Spin) (R t s u K J : ℝ)
    (h : Admissible g R t K) (hs : 0 < s) (hsR : s < R)
    (hu : 0 < u) (hut : u < t) (h' : Admissible g s u J)
    (X : Record R) (a : EuclideanSpace ℂ Index)
    (hX : theta groupedB s ‖X‖ < 1)
    (hY : theta groupedB u ‖transport g R t K h X‖ < 1) :
    horizontalRecord u t hu h.2.1 hut (transport g R t K h X) (directionAction g a) =
      transport g s u J h' (horizontalRecord s R hs h.1 hsR X a) := by
  apply record_toFamily_injective u hu
  rw [horizontalRecord_toFamily u t hu h.2.1 hut _ _ hY,transport_toFamily,
    horizontalRecord_toFamily s R hs h.1 hsR X a hX]
  exact originalFullField_transport g R t K h X a

/-- Changed-frame retains its own label g and inverse direction,with the SAME physical routes. -/
theorem horizontalRecord_changedTransport (g : Spin) (R t s u K J : ℝ)
    (h : Admissible g⁻¹ R t K) (hs : 0 < s) (hsR : s < R)
    (hu : 0 < u) (hut : u < t) (h' : Admissible g⁻¹ s u J)
    (X : Record R) (a : EuclideanSpace ℂ Index)
    (hX : theta groupedB s ‖X‖ < 1)
    (hY : theta groupedB u ‖changedTransport g R t K h X‖ < 1) :
    horizontalRecord u t hu h.2.1 hut (changedTransport g R t K h X) (directionAction g⁻¹ a) =
      changedTransport g s u J h' (horizontalRecord s R hs h.1 hsR X a) := by
  simpa only [changedTransport] using
    horizontalRecord_transport g⁻¹ R t s u K J h hs hsR hu hut h' X a hX hY

end ProjectiveTwistorEinsteinGerms.OriginalSpinHorizontalRecordCovariance
