module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualIndependentTimeReadback
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFormalGenerator

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedSpencerLinear OriginalPositionListCoefficient
open OriginalRecordPointHorizontal NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedOriginalReconstruction NormalizedQGroupedPaperExpansion
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalLeadingFamily
open ActualOriginalHorizontalField ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open ActualOriginalFormalEvaluation ActualIndependentTimeReadback
open scoped BigOperators

/-- Partition arbitrary linear word observations over a finite cover of the original orders. -/
theorem wordMoment_sum_orderParts (P : RecordWords) (S : Finset (List ℕ))
    (hs : orderSupport P ⊆ S) (F : List RecordVariable → ℂ) :
    (∑ v ∈ S, wordMoment (orderPart v P) F) = wordMoment P F := by
  classical
  revert hs
  induction P with
  | nil => intro _; simp [orderPart,wordMoment]
  | cons t P ih =>
    intro hs
    have ht : orderWord t.2 ∈ S := hs (by simp [orderSupport])
    have hsP : orderSupport P ⊆ S := by
      intro v hv
      apply hs
      simp only [orderSupport,List.map_cons,List.toFinset_cons,Finset.mem_insert]
      exact Or.inr hv
    have hc (v : List ℕ) : wordMoment (orderPart v (t::P)) F =
        (if orderWord t.2 = v then t.1 • F t.2 else 0)+wordMoment (orderPart v P) F := by
      by_cases h : orderWord t.2 = v <;> simp [orderPart,wordMoment,h]
    simp_rw [hc]
    rw [Finset.sum_add_distrib,ih hsP]
    have hh : (∑ v ∈ S, if orderWord t.2 = v then t.1 • F t.2 else 0) = t.1 • F t.2 := by
      simp [eq_comm,ht]
    rw [hh]
    rfl

theorem positiveTimeRead_sum_paper (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates (r+4) r) :
    (∑ v ∈ paperSupport r, positiveTimeRead T k h r q v) =
      wordMoment (NormalizedSpencerCore.recursiveWord h r (0,q)) (wordTimeCoefficient T k) := by
  classical
  have he : (∑ v ∈ paperSupport r, positiveTimeRead T k h r q v) =
      ∑ v ∈ allOrderSupport r, positiveTimeRead T k h r q v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hn
    have hc : ¬ CorrectOrders r v := fun hc => hn (Finset.mem_filter.mpr ⟨hv,hc⟩)
    unfold positiveTimeRead
    rw [positive_bad_orders_zero _ r (bad_of_not_correct r v hc)]
    simp only [zero_apply,Pi.zero_apply,map_zero,Finset.sum_const_zero]
  rw [he]
  simp_rw [positiveTimeRead_orderPart]
  exact wordMoment_sum_orderParts _ _ (source_support_subset r h (0,q)) _

theorem negativeTimeRead_sum_paper (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates r (r+4)) :
    (∑ v ∈ paperSupport r, negativeTimeRead T k h r q v) =
      wordMoment (NormalizedSpencerCore.recursiveWord h r (1,(q.2,q.1))) (wordTimeCoefficient T k) := by
  classical
  have he : (∑ v ∈ paperSupport r, negativeTimeRead T k h r q v) =
      ∑ v ∈ allOrderSupport r, negativeTimeRead T k h r q v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hn
    have hc : ¬ CorrectOrders r v := fun hc => hn (Finset.mem_filter.mpr ⟨hv,hc⟩)
    unfold negativeTimeRead
    rw [negative_bad_orders_zero _ r (bad_of_not_correct r v hc)]
    simp only [zero_apply,Pi.zero_apply,map_zero,Finset.sum_const_zero]
  rw [he]
  simp_rw [negativeTimeRead_orderPart]
  exact wordMoment_sum_orderParts _ _ (source_support_subset r h (1,(q.2,q.1))) _

def plusRead (r : ℕ) (q : Coordinates (r+4) r) : GroupedInput r →ₗ[ℂ] ℂ :=
  (mixedComponent ℂ (r+4) r q.1 q.2).comp
    ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _))

def minusRead (r : ℕ) (q : Coordinates r (r+4)) : GroupedInput r →ₗ[ℂ] ℂ :=
  (mixedComponent ℂ r (r+4) q.1 q.2).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _))

theorem plusRead_apply (r : ℕ) (q : Coordinates (r+4) r) (V : GroupedInput r) :
    plusRead r q V = mixedComponent ℂ (r+4) r q.1 q.2 V.1.1 := rfl

theorem minusRead_apply (r : ℕ) (q : Coordinates r (r+4)) (V : GroupedInput r) :
    minusRead r q V = mixedComponent ℂ r (r+4) q.1 q.2 V.1.2 := rfl

theorem plusRead_coefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (q : Coordinates (r+4) r)
    (a : EuclideanSpace ℂ Index) (V : ∀ i, GroupedInput (j i)) :
    plusRead r q (groupedCoefficient j r a V) =
      ∑ h, a h • mixedComponent ℂ (r+4) r q.1 q.2 (positiveGroupedMap j r V h) := by
  rw [plusRead_apply,groupedCoefficient_apply]
  change mixedComponent ℂ (r+4) r q.1 q.2 (∑ h, a h • positiveGroupedMap j r V h) = _
  simp only [map_sum,map_smul]

theorem minusRead_coefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (q : Coordinates r (r+4))
    (a : EuclideanSpace ℂ Index) (V : ∀ i, GroupedInput (j i)) :
    minusRead r q (groupedCoefficient j r a V) =
      ∑ h, a h • mixedComponent ℂ r (r+4) q.1 q.2 (negativeGroupedMap j r V h) := by
  rw [minusRead_apply,groupedCoefficient_apply]
  change mixedComponent ℂ r (r+4) q.1 q.2 (∑ h, a h • negativeGroupedMap j r V h) = _
  simp only [map_sum,map_smul]

theorem plusRead_timeCoefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (q : Coordinates (r+4) r)
    (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k : ℕ) :
    plusRead r q (timeCoefficient j r a T k) =
      ∑ h, a h • ∑ ell ∈ allocations d k, mixedComponent ℂ (r+4) r q.1 q.2
        (positiveGroupedMap j r (fun i => T (ell i) (j i)) h) := by
  classical
  unfold timeCoefficient
  rw [map_sum]
  simp_rw [plusRead_coefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.smul_sum]

theorem minusRead_timeCoefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (q : Coordinates r (r+4))
    (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k : ℕ) :
    minusRead r q (timeCoefficient j r a T k) =
      ∑ h, a h • ∑ ell ∈ allocations d k, mixedComponent ℂ r (r+4) q.1 q.2
        (negativeGroupedMap j r (fun i => T (ell i) (j i)) h) := by
  classical
  unfold timeCoefficient
  rw [map_sum]
  simp_rw [minusRead_coefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.smul_sum]

theorem plusRead_nonlinearTime (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ)
    (q : Coordinates (r+4) r) :
    plusRead r q (nonlinearTimeCoefficient a T k r) =
      ∑ h, a h • wordMoment (NormalizedSpencerCore.recursiveWord h r (0,q)) (wordTimeCoefficient T k) := by
  classical
  unfold nonlinearTimeCoefficient
  rw [map_sum]
  simp_rw [plusRead_timeCoefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ v ∈ paperSupport r, a h • positiveTimeRead T k h r q v) = _
  rw [← Finset.smul_sum,positiveTimeRead_sum_paper]

theorem minusRead_nonlinearTime (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ)
    (q : Coordinates r (r+4)) :
    minusRead r q (nonlinearTimeCoefficient a T k r) =
      ∑ h, a h • wordMoment (NormalizedSpencerCore.recursiveWord h r (1,(q.2,q.1))) (wordTimeCoefficient T k) := by
  classical
  unfold nonlinearTimeCoefficient
  rw [map_sum]
  simp_rw [minusRead_timeCoefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ v ∈ paperSupport r, a h • negativeTimeRead T k h r q v) = _
  rw [← Finset.smul_sum,negativeTimeRead_sum_paper]

/-- The original positive generator formal substitution has EXACTLY the constructed time coefficient. -/
theorem coeff_HPoint_positive (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ)
    (q : Coordinates (r+4) r) :
    PowerSeries.coeff k (formalRecordEvaluation T (HPoint (tangentPoint a) (originalRecordVariable r (0,q)))) =
      mixedComponent ℂ (r+4) r q.1 q.2 (horizontalTimeCoefficient a T k r).1.1 := by
  rw [coeff_formal_HPoint]
  change _ = plusRead r q (horizontalTimeCoefficient a T k r)
  unfold horizontalTimeCoefficient
  rw [map_add,plusRead_nonlinearTime]
  have hL : plusRead r q (leadingAt a r (T k (r+1))) =
      recordEvaluation (freeFields (T k)) (scalarField (T k)) (leadingPoint (tangentPoint a) r (0,q)) :=
    leadingFamily_positive_component (T k) a r q
  rw [hL]

/-- Native negative spin count order is preserved in the formal substitution. -/
theorem coeff_HPoint_negative (a : EuclideanSpace ℂ Index) (T : ℕ → Family) (k r : ℕ)
    (q : Coordinates r (r+4)) :
    PowerSeries.coeff k (formalRecordEvaluation T (HPoint (tangentPoint a) (originalRecordVariable r (1,(q.2,q.1))))) =
      mixedComponent ℂ r (r+4) q.1 q.2 (horizontalTimeCoefficient a T k r).1.2 := by
  rw [coeff_formal_HPoint]
  change _ = minusRead r q (horizontalTimeCoefficient a T k r)
  unfold horizontalTimeCoefficient
  rw [map_add,minusRead_nonlinearTime]
  have hL : minusRead r q (leadingAt a r (T k (r+1))) =
      recordEvaluation (freeFields (T k)) (scalarField (T k)) (leadingPoint (tangentPoint a) r (1,(q.2,q.1))) :=
    leadingFamily_negative_component (T k) a r q
  rw [hL]

theorem formal_positive_flow_equation (a : EuclideanSpace ℂ Index) (X0 : Family) (r : ℕ)
    (q : Coordinates (r+4) r) :
    PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) (originalRecordVariable r (0,q))) =
      formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) (originalRecordVariable r (0,q))) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_derivative,coeff_formal_positive_input,coeff_HPoint_positive]
  have h := congrArg (plusRead r q) (tensorCoefficients_equation a X0 k r)
  simpa only [map_smul,plusRead_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] using h

theorem formal_negative_flow_equation (a : EuclideanSpace ℂ Index) (X0 : Family) (r : ℕ)
    (q : Coordinates r (r+4)) :
    PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) (originalRecordVariable r (1,(q.2,q.1)))) =
      formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) (originalRecordVariable r (1,(q.2,q.1)))) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_derivative,coeff_formal_negative_input,coeff_HPoint_negative]
  have h := congrArg (minusRead r q) (tensorCoefficients_equation a X0 k r)
  simpa only [map_smul,minusRead_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] using h

theorem formal_cosmological_flow_equation (a : EuclideanSpace ℂ Index) (X0 : Family) :
    PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) cosmologicalVariable) =
      formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) cosmologicalVariable) := by
  rw [formal_cosmological_constant,PowerSeries.derivative_C,HPoint_cosmological_zero,map_zero]

/-- The constructed initialized series solves EVERY original polynomial generator equation. -/
theorem formal_generator_equation (a : EuclideanSpace ℂ Index) (X0 : Family) (x : RecordVariable) :
    PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) (MvPolynomial.X x)) =
      formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) (MvPolynomial.X x)) := by
  rcases x with u | ⟨r,c,q⟩
  · cases u
    exact formal_cosmological_flow_equation a X0
  · fin_cases c
    · exact formal_positive_flow_equation a X0 r q
    · exact formal_negative_flow_equation a X0 r (q.2,q.1)

/-- The actual initialized formal solution intertwines differentiation with HPoint on the ENTIRE original polynomial algebra. -/
theorem formal_polynomial_flow_equation (a : EuclideanSpace ℂ Index) (X0 : Family) (P : RecordPolynomial) :
    PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) P) =
      formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) P) := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial =>
      PowerSeries.derivative (formalRecordEvaluation (tensorCoefficients a X0) p) =
        formalRecordEvaluation (tensorCoefficients a X0) (HPoint (tangentPoint a) p)) P ?_ ?_ ?_
  · intro c
    have hc : HPoint (tangentPoint a) (MvPolynomial.C c) = 0 :=
      (HPoint (tangentPoint a)).map_algebraMap c
    rw [hc,map_zero,formalRecordEvaluation,MvPolynomial.aeval_C]
    exact PowerSeries.derivative_C
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro p x hp
    have hx := formal_generator_equation a X0 x
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp,hx]

theorem formal_polynomial_initial (a : EuclideanSpace ℂ Index) (X0 : Family) (P : RecordPolynomial) :
    PowerSeries.constantCoeff (formalRecordEvaluation (tensorCoefficients a X0) P) =
      recordEvaluation (freeFields X0) (scalarField X0) P := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial =>
      PowerSeries.constantCoeff (formalRecordEvaluation (tensorCoefficients a X0) p) =
        recordEvaluation (freeFields X0) (scalarField X0) p) P ?_ ?_ ?_
  · intro c
    simp [formalRecordEvaluation,recordEvaluation]
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro p x hp
    rw [map_mul,map_mul,map_mul,hp]
    have hx : PowerSeries.constantCoeff (formalRecordEvaluation (tensorCoefficients a X0) (MvPolynomial.X x)) =
        recordAssignment (freeFields X0) (scalarField X0) x := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,formalRecordEvaluation_X,
        coeff_recordSeries,tensorCoefficients_zero]
    rw [hx]
    simp only [recordEvaluation,MvPolynomial.aeval_X]

end ProjectiveTwistorEinsteinGerms.ActualOriginalFormalGenerator
end
