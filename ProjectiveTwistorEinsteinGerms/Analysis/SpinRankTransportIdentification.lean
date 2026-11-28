module

public import ProjectiveTwistorEinsteinGerms.Analysis.SpinRankNormalSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinRecordCompatibility

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpinRankTransportIdentification

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorSlotHilbertBound
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace FiniteSpinOriginalHilbert
open HilbertTensorSlotMultilinear GroupedSpinTensorCML WeightedRecordRankMaps
open SpinRankFiniteSeries SpinRankNormalSeries FullSpinRecordCompatibility FiniteSpinRecordAction
open scoped BigOperators

theorem rankRead_radiusInsert_self (R t : ℝ) (r : ℕ) (V : Fiber r) :
    rankRead t r (radiusInsert R t r V) = (((t/R)^r : ℝ) : ℂ) • V := by
  change (((t/R)^r : ℝ) : ℂ) • (lp.single 1 r V) r = _
  rw [lp.single_apply_self]

theorem rankRead_radiusInsert_ne (R t : ℝ) (s r : ℕ) (hne : s ≠ r) (V : Fiber r) :
    rankRead t s (radiusInsert R t r V) = 0 := by
  change (((t/R)^r : ℝ) : ℂ) • (lp.single 1 r V) s = 0
  rw [lp.single_apply_ne 1 r V hne,smul_zero]

theorem rankRead_tensorSum (R t : ℝ) (p : Parameter R)
    (h : Summable (fun r => tensorRank R t r p)) (s : ℕ) :
    rankRead t s (SpinRankNormalSeries.tensorSum R t p) =
      (((t/R)^s : ℝ) : ℂ) • groupedCML s (parameterSlots R s p) := by
  rw [SpinRankNormalSeries.tensorSum,(rankRead t s).map_tsum h]
  simp only [tensorRank]
  rw [tsum_eq_single s (fun r hr =>
    rankRead_radiusInsert_ne R t s r (Ne.symm hr) (groupedCML r (parameterSlots R r p)))]
  exact rankRead_radiusInsert_self R t s _

theorem rankRead_lambdaRecord (R t : ℝ) (s : ℕ) (X : Record R) :
    rankRead t s (lambdaRecord R t X) =
      (((t/R)^s : ℝ) : ℂ) • lambdaCLM s (rankRead R s X) := by
  by_cases hs : s = 0
  · subst s
    change (lp.single 1 0 (lambdaCLM 0 (rankRead R 0 X))) 0 = _
    rw [lp.single_apply_self,pow_zero,Complex.ofReal_one,one_smul]
  · rw [lambdaCLM_positive_rank s (Nat.pos_of_ne_zero hs)]
    change (lp.single 1 0 (lambdaCLM 0 (rankRead R 0 X))) s = _
    rw [lp.single_apply_ne 1 0 _ hs,smul_zero]

theorem rankRead_fullSum (R t : ℝ) (p : Parameter R)
    (h : Summable (fun r => tensorRank R t r p)) (s : ℕ) :
    rankRead t s (fullSum R t p) = (((t/R)^s : ℝ) : ℂ) •
      (groupedCML s (parameterSlots R s p)+lambdaCLM s (rankRead R s p.2)) := by
  rw [fullSum,(rankRead t s).map_add,rankRead_tensorSum R t p h,rankRead_lambdaRecord,smul_add]

/-- Only the LAST tensor slot carries the source weight;matrix slots are unchanged. -/
theorem parameterSlots_weighted (R : ℝ) (hR : 0 < R) (r : ℕ)
    (A B : SpinMatrix) (X : Record R) :
    parameterSlots R r ((positiveOperator A,positiveOperator B),X) =
      Function.update (groupInputs r A B (toFamily R X r)) (.inr ())
        ((weight R r : ℂ) • groupInputs r A B (toFamily R X r) (.inr ())) := by
  classical
  funext s
  cases s with
  | inl i =>
    cases i with
    | inl _ => simp [parameterSlots,groupInputs,pairMatrices]
    | inr _ => simp [parameterSlots,groupInputs,pairMatrices,swapPair]
  | inr s =>
    cases s
    rw [Function.update_self]
    exact rankRead_toFamily R hR r X

theorem groupedCML_weighted (R : ℝ) (hR : 0 < R) (r : ℕ)
    (A B : SpinMatrix) (X : Record R) :
    groupedCML r (parameterSlots R r ((positiveOperator A,positiveOperator B),X)) =
      (weight R r : ℂ) • groupedCML r (groupInputs r A B (toFamily R X r)) := by
  classical
  rw [parameterSlots_weighted R hR]
  change (groupedCML r).toMultilinearMap
    (Function.update (groupInputs r A B (toFamily R X r)) (.inr ())
      ((weight R r : ℂ) • groupInputs r A B (toFamily R X r) (.inr ()))) = _
  rw [MultilinearMap.map_update_smul,Function.update_eq_self]
  rfl

/-- Native matrices of the EXPLICIT Factor GROUP inverses,with TRUE Hilbert norms. -/
def spinOperators (g : Spin) : OperatorPair :=
  (positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix),positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix))

theorem spinOperators_norm_bound (g : Spin) (R t K : ℝ) (h : Admissible g R t K) :
    ‖spinOperators g‖ ≤ K := norm_prod_le_iff.mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩

/-- A proof-independent actual Spin map;its true normal series is identified below. -/
def spinRecordMap (R t : ℝ) (g : Spin) (X : Record R) : Record t := fullSum R t (spinOperators g,X)

theorem spinRecordMap_rankRead (g : Spin) (R t K : ℝ) (h : Admissible g R t K)
    (hstrict : t*K^2 < R) (X : Record R) (r : ℕ) :
    rankRead t r (spinRecordMap R t g X) =
      (weight t r : ℂ) • fiberEquiv r (groupedAction g r (toFamily R X r)) := by
  have hs := tensorRank_summable R t K h.1 h.2.1 h.2.2.1 hstrict
    (spinOperators g,X) (spinOperators_norm_bound g R t K h)
  change rankRead t r (fullSum R t (spinOperators g,X)) = _
  rw [rankRead_fullSum R t _ hs]
  change (((t/R)^r : ℝ) : ℂ) •
    (groupedCML r (parameterSlots R r
      ((positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix),
        positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)),X))+
      lambdaCLM r (rankRead R r X)) = _
  rw [groupedCML_weighted R h.1,rankRead_toFamily R h.1,
    (lambdaCLM r).map_smul,← smul_add,active_fullSpin_diagonal,smul_smul]
  have hw : ((((t/R)^r : ℝ) : ℂ)*(weight R r : ℂ)) = (weight t r : ℂ) := by
    exact_mod_cast radius_ratio_weight R t h.1 r
  rw [hw]

/-- Equality with the SAME existing constructed transport,not merely coordinate compatibility. -/
theorem spinRecordMap_eq_transport (g : Spin) (R t K : ℝ) (h : Admissible g R t K)
    (hstrict : t*K^2 < R) (X : Record R) :
    spinRecordMap R t g X = transport g R t K h X := by
  apply lp.ext
  funext r
  change rankRead t r (spinRecordMap R t g X) = rankRead t r (transport g R t K h X)
  rw [spinRecordMap_rankRead g R t K h hstrict,rankRead_toFamily t h.2.1,
    transport_toFamily,familyAction_apply]

end ProjectiveTwistorEinsteinGerms.SpinRankTransportIdentification
