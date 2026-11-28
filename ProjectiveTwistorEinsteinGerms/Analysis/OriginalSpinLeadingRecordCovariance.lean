module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinPointInsertionCovariance
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalLeadingFamily
public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinRecordCompatibility

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinLeadingRecordCovariance

open FixedTangent Spinor PlaneWaves SpinConnectionAlgebra FullSpinGroup
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace ActualOriginalLeadingFamily
open FiniteSpinCovariantAction FiniteSpinOriginalHilbert FiniteSpinRecordAction
open FullSpinRecordCompatibility SpinPointInsertionCovariance
open OriginalRecordPointHorizontal

/-- The actual vector action in the ORIGINAL Euclidean direction coordinates. -/
def directionLinear (g : Spin) : EuclideanSpace ℂ Index →ₗ[ℂ] EuclideanSpace ℂ Index where
  toFun a := WithLp.toLp 2 (vectorAction g (tangentPoint a))
  map_add' a b := by
    ext h
    change vectorAction g (tangentPoint a + tangentPoint b) h =
      vectorAction g (tangentPoint a) h + vectorAction g (tangentPoint b) h
    rw [map_add]
    rfl
  map_smul' c a := by
    ext h
    change vectorAction g (c • tangentPoint a) h = c * vectorAction g (tangentPoint a) h
    rw [map_smul]
    rfl

def directionCLM (g : Spin) : EuclideanSpace ℂ Index →L[ℂ] EuclideanSpace ℂ Index :=
  (directionLinear g).toContinuousLinearMap

def directionAction (g : Spin) (a : EuclideanSpace ℂ Index) : EuclideanSpace ℂ Index :=
  directionCLM g a

theorem tangentPoint_directionAction (g : Spin) (a : EuclideanSpace ℂ Index) :
    tangentPoint (directionAction g a) = vectorAction g (tangentPoint a) := rfl

/-- No complex Spin isometry is assumed: use the actual direction operator norm. -/
theorem directionAction_norm_le (g : Spin) (a : EuclideanSpace ℂ Index) :
    ‖directionAction g a‖ ≤ ‖directionCLM g‖ * ‖a‖ := (directionCLM g).le_opNorm a

/-- Both native spins,coefficient ONE,and the original scalar velocity ZERO. -/
theorem leadingAt_active (g : Spin) (a : EuclideanSpace ℂ Index) (r : ℕ)
    (V : GroupedInput (r+1)) :
    leadingAt (directionAction g a) r (groupedAction g (r+1) V) =
      groupedAction g r (leadingAt a r V) := by
  apply Prod.ext
  · apply Prod.ext
    · change insertPlusPoint (tangentPoint (directionAction g a)) r
        (active g ((r+1)+4) (r+1) V.1.1) =
        active g (r+4) r (insertPlusPoint (tangentPoint a) r V.1.1)
      rw [tangentPoint_directionAction]
      exact insertPlusPoint_active g (tangentPoint a) r V.1.1
    · change insertMinusPoint (tangentPoint (directionAction g a)) r
        (active g (r+1) ((r+1)+4) V.1.2) =
        active g r (r+4) (insertMinusPoint (tangentPoint a) r V.1.2)
      rw [tangentPoint_directionAction]
      exact insertMinusPoint_active g (tangentPoint a) r V.1.2
  · rfl

theorem leadingAt_transformed_scalar_zero (g : Spin) (a : EuclideanSpace ℂ Index) (r : ℕ)
    (V : GroupedInput (r+1)) :
    (leadingAt (directionAction g a) r (groupedAction g (r+1) V)).2 = 0 := rfl

theorem leadingAt_transformed_norm_le (g : Spin) (a : EuclideanSpace ℂ Index) (r : ℕ)
    (V : GroupedInput (r+1)) :
    groupedNorm r (leadingAt (directionAction g a) r (groupedAction g (r+1) V)) ≤
      (‖directionCLM g‖ * ‖a‖) * groupedNorm (r+1) (groupedAction g (r+1) V) :=
  (leadingAt_norm_le (directionAction g a) r _).trans
    (mul_le_mul_of_nonneg_right (directionAction_norm_le g a) (groupedNorm_nonneg _ _))

theorem leadingFamily_active (g : Spin) (a : EuclideanSpace ℂ Index) (F : Family) :
    leadingFamily (directionAction g a) (familyAction g F) =
      familyAction g (leadingFamily a F) := by
  funext r
  exact leadingAt_active g a r (F (r+1))

/-- The two actual leading/Spin routes agree at the SAME positive output radius. -/
theorem leadingRecord_active (g : Spin) (R t s u K J : ℝ)
    (h : Admissible g R t K) (hs : 0 < s) (hsR : s < R)
    (hu : 0 < u) (hut : u < t) (h' : Admissible g s u J)
    (a : EuclideanSpace ℂ Index) (X : Record R) :
    leadingRecord u t hu h.2.1 hut (transport g R t K h X) (directionAction g a) =
      transport g s u J h' (leadingRecord s R hs h.1 hsR X a) := by
  apply record_toFamily_injective u hu
  simp only [leadingRecord_toFamily,transport_toFamily,leadingFamily_active]

/-- Changed-frame convention retains its own g label and inverse direction. -/
theorem leadingRecord_changedTransport (g : Spin) (R t s u K J : ℝ)
    (h : Admissible g⁻¹ R t K) (hs : 0 < s) (hsR : s < R)
    (hu : 0 < u) (hut : u < t) (h' : Admissible g⁻¹ s u J)
    (a : EuclideanSpace ℂ Index) (X : Record R) :
    leadingRecord u t hu h.2.1 hut (changedTransport g R t K h X)
        (directionAction g⁻¹ a) =
      changedTransport g s u J h' (leadingRecord s R hs h.1 hsR X a) :=
  leadingRecord_active g⁻¹ R t s u K J h hs hsR hu hut h' a X

/-- The transformed direction and Record input use their actual finite bounds. -/
theorem leadingRecord_transformed_norm_bound (g : Spin) (R t u K : ℝ)
    (h : Admissible g R t K) (hu : 0 < u) (hut : u < t)
    (a : EuclideanSpace ℂ Index) (X : Record R) :
    ‖leadingRecord u t hu h.2.1 hut (transport g R t K h X) (directionAction g a)‖ ≤
      ((‖directionCLM g‖ * ‖a‖)/(t-u)) * (K^4 * ‖X‖) := by
  have hX : ‖transport g R t K h X‖ ≤ K^4 * ‖X‖ :=
    ((transport g R t K h).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right (transport_norm_bound g R t K h) (norm_nonneg X))
  calc
    _ ≤ (‖directionAction g a‖/(t-u)) * ‖transport g R t K h X‖ :=
      leadingRecord_norm_bound u t hu h.2.1 hut _ _
    _ ≤ ((‖directionCLM g‖ * ‖a‖)/(t-u)) * ‖transport g R t K h X‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (directionAction_norm_le g a) (sub_pos.mpr hut).le)
        (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hX
      (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg a)) (sub_pos.mpr hut).le)

end ProjectiveTwistorEinsteinGerms.OriginalSpinLeadingRecordCovariance
