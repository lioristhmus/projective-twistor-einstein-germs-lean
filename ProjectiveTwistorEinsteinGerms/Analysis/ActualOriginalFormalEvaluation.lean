module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalFlow
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordSubstitution
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFormalEvaluation

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OriginalPositionListCoefficient OriginalHorizontalHighestInsertion
open OriginalRecordPointHorizontal NormalizedSpencerFidelity NormalizedQGroupedInput
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalLeadingFamily
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open scoped BigOperators

/-- The actual original component assignment,with its ordinary time coefficients. -/
def recordSeries (T : ℕ → Family) (x : RecordVariable) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => recordAssignment (freeFields (T n)) (scalarField (T n)) x)

def formalRecordEvaluation (T : ℕ → Family) : RecordPolynomial →ₐ[ℂ] PowerSeries ℂ :=
  MvPolynomial.aeval (recordSeries T)

theorem coeff_recordSeries (T : ℕ → Family) (x : RecordVariable) (k : ℕ) :
    PowerSeries.coeff k (recordSeries T x) = recordAssignment (freeFields (T k)) (scalarField (T k)) x :=
  PowerSeries.coeff_mk _ _

theorem formalRecordEvaluation_X (T : ℕ → Family) (x : RecordVariable) :
    formalRecordEvaluation T (MvPolynomial.X x) = recordSeries T x := MvPolynomial.aeval_X _ _

/-- Exact polynomial equality transports to formal evaluation over the SAME original variables. -/
theorem formalRecordEvaluation_aggregate (T : ℕ → Family) (P : RecordWords) :
    formalRecordEvaluation T (aggregate P) = evaluate (recordSeries T) P := by
  have h := map_evaluate (formalRecordEvaluation T) (MvPolynomial.X : RecordVariable → RecordPolynomial) P
  simpa only [aggregate,formalRecordEvaluation,MvPolynomial.aeval_X] using h

theorem formalRecordEvaluation_QRecord (T : ℕ → Family) (h : Index) (r : ℕ) (q : ProjectionRow r) :
    formalRecordEvaluation T (QRecord h r q) = evaluate (recordSeries T) (NormalizedSpencerCore.recursiveWord h r q) := by
  rw [← aggregate_recursive,formalRecordEvaluation_aggregate]

/-- Convert the library's finitely supported allocation to the SAME ordered tuple allocation. -/
theorem coeff_product_allocations {d : ℕ} (F : Fin d → PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (∏ i, F i) =
      ∑ ell ∈ allocations d k, ∏ i, PowerSeries.coeff (ell i) (F i) := by
  classical
  rw [PowerSeries.coeff_prod]
  unfold Finset.finsuppAntidiag
  rw [Finset.sum_map]
  change (∑ ell ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) k).attach,
    ∏ i, PowerSeries.coeff (ell.val i) (F i)) = _
  have ha := Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset (Fin d)) k)
    (fun ell : Fin d → ℕ => ∏ i, PowerSeries.coeff (ell i) (F i))
  rw [ha,Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rfl

theorem wordValue_product (F : RecordVariable → PowerSeries ℂ) (w : List RecordVariable) :
    wordValue F w = ∏ i : Fin w.length, F (w.get i) := by
  have h {d : ℕ} (x : Fin d → RecordVariable) : wordValue F (List.ofFn x) = ∏ i, F (x i) := by
    induction d with
    | zero => simp [wordValue]
    | succ d ih => simp only [List.ofFn_succ,wordValue,Fin.prod_univ_succ,ih]
  simpa only [List.ofFn_get] using h w.get

def wordTimeCoefficient (T : ℕ → Family) (k : ℕ) (w : List RecordVariable) : ℂ :=
  ∑ ell ∈ allocations w.length k, ∏ i,
    recordAssignment (freeFields (T (ell i))) (scalarField (T (ell i))) (w.get i)

theorem coeff_wordValue (T : ℕ → Family) (w : List RecordVariable) (k : ℕ) :
    PowerSeries.coeff k (wordValue (recordSeries T) w) = wordTimeCoefficient T k w := by
  rw [wordValue_product,coeff_product_allocations]
  simp only [coeff_recordSeries,wordTimeCoefficient]

theorem coeff_evaluate_wordMoment (T : ℕ → Family) (P : RecordWords) (k : ℕ) :
    PowerSeries.coeff k (evaluate (recordSeries T) P) = wordMoment P (wordTimeCoefficient T k) := by
  induction P with
  | nil => simp [evaluate,wordMoment]
  | cons t P ih =>
    change PowerSeries.coeff k (t.1 • wordValue (recordSeries T) t.2+evaluate (recordSeries T) P) = _
    rw [map_add,map_smul,coeff_wordValue,ih]
    rfl

theorem coeff_formal_QRecord (T : ℕ → Family) (h : Index) (r : ℕ) (q : ProjectionRow r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (QRecord h r q)) =
      wordMoment (NormalizedSpencerCore.recursiveWord h r q) (wordTimeCoefficient T k) := by
  rw [formalRecordEvaluation_QRecord,coeff_evaluate_wordMoment]

theorem coeff_formal_leadingRecord (T : ℕ → Family) (h : Index) (r : ℕ) (q : ProjectionRow r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (leadingRecord h r q)) =
      recordEvaluation (freeFields (T k)) (scalarField (T k)) (leadingRecord h r q) := by
  unfold OriginalHorizontalHighestInsertion.leadingRecord
  split_ifs
  all_goals simp only [originalRecordVariable,formalRecordEvaluation_X,coeff_recordSeries,
    recordEvaluation,MvPolynomial.aeval_X]

theorem coeff_formal_leadingPoint (T : ℕ → Family) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (q : ProjectionRow r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (leadingPoint (tangentPoint a) r q)) =
      recordEvaluation (freeFields (T k)) (scalarField (T k)) (leadingPoint (tangentPoint a) r q) := by
  simp only [leadingPoint,map_sum,map_smul,coeff_formal_leadingRecord]

theorem coeff_formal_QPoint (T : ℕ → Family) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (q : ProjectionRow r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (QPoint (tangentPoint a) r q)) =
      ∑ h, a h • wordMoment (NormalizedSpencerCore.recursiveWord h r q) (wordTimeCoefficient T k) := by
  simp only [QPoint,map_sum,map_smul,coeff_formal_QRecord,tangentPoint]

/-- All ordinary time coefficients of the ORIGINAL HPoint polynomial,not just time zero. -/
theorem coeff_formal_HPoint (T : ℕ → Family) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (q : ProjectionRow r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (HPoint (tangentPoint a) (originalRecordVariable r q))) =
      recordEvaluation (freeFields (T k)) (scalarField (T k)) (leadingPoint (tangentPoint a) r q)+
      ∑ h, a h • wordMoment (NormalizedSpencerCore.recursiveWord h r q) (wordTimeCoefficient T k) := by
  rw [(HPoint_generator (tangentPoint a) r q).1,map_add,map_add,
    coeff_formal_leadingPoint,coeff_formal_QPoint]

theorem coeff_formal_positive_input (T : ℕ → Family) (r : ℕ)
    (q : OrderedSpencerLinear.Coordinates (r+4) r) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (originalRecordVariable r (0,q))) =
      mixedComponent ℂ (r+4) r q.1 q.2 (T k r).1.1 := by
  simp [originalRecordVariable,formalRecordEvaluation_X,coeff_recordSeries,recordAssignment,freeFields]

theorem coeff_formal_negative_input (T : ℕ → Family) (r : ℕ)
    (q : OrderedSpencerLinear.Coordinates r (r+4)) (k : ℕ) :
    PowerSeries.coeff k (formalRecordEvaluation T (originalRecordVariable r (1,(q.2,q.1)))) =
      mixedComponent ℂ r (r+4) q.1 q.2 (T k r).1.2 := by
  simp [originalRecordVariable,formalRecordEvaluation_X,coeff_recordSeries,recordAssignment,freeFields]

theorem formal_cosmological_constant (a : EuclideanSpace ℂ Index) (X0 : Family) :
    formalRecordEvaluation (tensorCoefficients a X0) cosmologicalVariable = PowerSeries.C (scalarField X0) := by
  apply PowerSeries.ext
  intro k
  rw [cosmologicalVariable,formalRecordEvaluation_X,coeff_recordSeries,PowerSeries.coeff_C]
  cases k with
  | zero => simp only [tensorCoefficients_zero]; rfl
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    change (tensorCoefficients a X0 (k+1) 0).2 scalarZero = 0
    rw [tensorCoefficients_positive_time_scalar_zero]
    rfl

end ProjectiveTwistorEinsteinGerms.ActualOriginalFormalEvaluation
end
