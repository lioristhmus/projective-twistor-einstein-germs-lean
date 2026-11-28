module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedOriginalReconstruction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQGroupedPaperExpansion

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open NormalizedQDegreeWeight NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedOriginalReconstruction NormalizedQPaperOperatorNorm
open OrderedSpencerLinear OrderedCandidateWords
open scoped BigOperators

/-- Wrong degree/order makes the ACTUAL entire positive grouped map
zero on EVERY independent input,not merely on original diagonal records. -/
theorem positive_bad_orders_zero {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hb : d < 2 ∨ (∑ i, j i) + 2 * d ≠ r + 3) : positiveGroupedMap j r = 0 := by
  classical
  apply MultilinearMap.ext
  intro X
  funext a
  rw [positiveGroupedMap_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : Available j c
  · by_contra hn
    have hg := positive_degree_weight (choiceWord j c) r (typedInputs j c X) a hn
    rw [choice_order_sum j c hc] at hg
    rcases hb with hd | hw
    · omega
    · exact hw hg.2
  · exact congrFun (typed_map_zero_of_inactive j c hc (positiveMap (choiceWord j c) r) X) a

/-- Wrong degree/order makes the ACTUAL entire negative grouped map
zero on EVERY independent input,not merely on original diagonal records. -/
theorem negative_bad_orders_zero {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hb : d < 2 ∨ (∑ i, j i) + 2 * d ≠ r + 3) : negativeGroupedMap j r = 0 := by
  classical
  apply MultilinearMap.ext
  intro X
  funext a
  rw [negativeGroupedMap_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : Available j c
  · by_contra hn
    have hg := negative_degree_weight (choiceWord j c) r (typedInputs j c X) a hn
    rw [choice_order_sum j c hc] at hg
    rcases hb with hd | hw
    · omega
    · exact hw hg.2
  · exact congrFun (typed_map_zero_of_inactive j c hc (negativeMap (choiceWord j c) r) X) a

def CorrectOrders (r : ℕ) (v : List ℕ) : Prop :=
  2 ≤ v.length ∧ (∑ i : Fin v.length, v.get i) + 2 * v.length = r + 3

theorem bad_of_not_correct (r : ℕ) (v : List ℕ) (h : ¬ CorrectOrders r v) :
    v.length < 2 ∨ (∑ i : Fin v.length, v.get i) + 2 * v.length ≠ r + 3 := by
  by_cases hd : 2 ≤ v.length
  · right
    intro hw
    exact h ⟨hd,hw⟩
  · left
    omega

/-- ONE finite support for all original outer directions,components and
both physical output chiralities. No particular component chooses a
different expansion in the final directional identity. -/
def allOrderSupport (r : ℕ) : Finset (List ℕ) := by
  classical
  exact Finset.univ.biUnion (fun s : Index × ProjectionRow r =>
    orderSupport (NormalizedSpencerCore.recursiveWord s.1 r s.2))

def paperSupport (r : ℕ) : Finset (List ℕ) := by
  classical
  exact (allOrderSupport r).filter (CorrectOrders r)

theorem source_support_subset (r : ℕ) (a : Index) (q : ProjectionRow r) :
    orderSupport (NormalizedSpencerCore.recursiveWord a r q) ⊆ allOrderSupport r := by
  classical
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨(a,q),Finset.mem_univ _,hv⟩

theorem orderPart_nil_of_not_mem (P : RecordWords) (v : List ℕ)
    (hv : v ∉ orderSupport P) : orderPart v P = [] := by
  classical
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have hP : t ∈ P := (List.mem_filter.mp ht).1
  have he : orderWord t.2 = v := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp ht).2
  apply hv
  rw [← he]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hP,rfl⟩)

theorem sum_orderParts_of_superset (P : RecordWords) (f : RecordVariable → ℂ)
    (S : Finset (List ℕ)) (hs : orderSupport P ⊆ S) :
    (∑ v ∈ S, evaluate f (orderPart v P)) = evaluate f P := by
  classical
  have he : (∑ v ∈ orderSupport P, evaluate f (orderPart v P)) =
      ∑ v ∈ S, evaluate f (orderPart v P) := by
    apply Finset.sum_subset hs
    intro v _ hv
    rw [orderPart_nil_of_not_mem P v hv]
    rfl
  exact he.symm.trans (sum_orderParts P f)

theorem positive_paper_component (r : ℕ) (a : Index) (U : FreeLists ℂ) (Λ : ℂ)
    (k : Coordinates (r + 4) (r)) :
    (∑ v ∈ paperSupport r, mixedComponent ℂ (r + 4) (r) k.1 k.2
      (positiveGroupedMap (fun i : Fin v.length => v.get i) r
        (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (0,k)) := by
  classical
  have hall : (∑ v ∈ allOrderSupport r, mixedComponent ℂ (r + 4) (r) k.1 k.2
      (positiveGroupedMap (fun i : Fin v.length => v.get i) r
        (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (0,k)) := by
    simp_rw [positive_order_part,List.ofFn_get]
    exact (sum_orderParts_of_superset
      (NormalizedSpencerCore.recursiveWord a r (0,k)) (recordAssignment U Λ)
        (allOrderSupport r) (source_support_subset r a (0,k))).trans
          (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (0,k))
  refine (Finset.sum_subset (Finset.filter_subset (CorrectOrders r) (allOrderSupport r)) ?_).trans hall
  intro v hv hn
  have hc : ¬ CorrectOrders r v := by
    intro hc
    exact hn (Finset.mem_filter.mpr ⟨hv,hc⟩)
  rw [positive_bad_orders_zero (fun i : Fin v.length => v.get i) r (bad_of_not_correct r v hc)]
  simp only [zero_apply,Pi.zero_apply,map_zero]

def originalPositive (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ) (a : Index) :
    MixedInput ℂ (r + 4) (r) :=
  (mixedRecordLinearEquiv ℂ (r + 4) (r)).symm
    (fun k => recordEvaluation U Λ (QRecord a r (0,k)))

theorem positive_paper_tensor (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ) :
    (∑ v ∈ paperSupport r, positiveGroupedMap (fun i : Fin v.length => v.get i) r
      (fun i => originalGrouped U Λ (v.get i))) = fun a => originalPositive r U Λ a := by
  funext a
  apply mixedComponent_ext ℂ
  intro i j
  simp only [Finset.sum_apply,map_sum,originalPositive,mixedComponent_inverse]
  exact positive_paper_component r a U Λ (i,j)

theorem negative_paper_component (r : ℕ) (a : Index) (U : FreeLists ℂ) (Λ : ℂ)
    (k : Coordinates (r) (r + 4)) :
    (∑ v ∈ paperSupport r, mixedComponent ℂ (r) (r + 4) k.1 k.2
      (negativeGroupedMap (fun i : Fin v.length => v.get i) r
        (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (1,(k.2,k.1))) := by
  classical
  have hall : (∑ v ∈ allOrderSupport r, mixedComponent ℂ (r) (r + 4) k.1 k.2
      (negativeGroupedMap (fun i : Fin v.length => v.get i) r
        (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (1,(k.2,k.1))) := by
    simp_rw [negative_order_part,List.ofFn_get]
    exact (sum_orderParts_of_superset
      (NormalizedSpencerCore.recursiveWord a r (1,(k.2,k.1))) (recordAssignment U Λ)
        (allOrderSupport r) (source_support_subset r a (1,(k.2,k.1)))).trans
          (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (1,(k.2,k.1)))
  refine (Finset.sum_subset (Finset.filter_subset (CorrectOrders r) (allOrderSupport r)) ?_).trans hall
  intro v hv hn
  have hc : ¬ CorrectOrders r v := by
    intro hc
    exact hn (Finset.mem_filter.mpr ⟨hv,hc⟩)
  rw [negative_bad_orders_zero (fun i : Fin v.length => v.get i) r (bad_of_not_correct r v hc)]
  simp only [zero_apply,Pi.zero_apply,map_zero]

def originalNegative (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ) (a : Index) :
    MixedInput ℂ (r) (r + 4) :=
  (mixedRecordLinearEquiv ℂ (r) (r + 4)).symm
    (fun k => recordEvaluation U Λ (QRecord a r (1,(k.2,k.1))))

theorem negative_paper_tensor (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ) :
    (∑ v ∈ paperSupport r, negativeGroupedMap (fun i : Fin v.length => v.get i) r
      (fun i => originalGrouped U Λ (v.get i))) = fun a => originalNegative r U Λ a := by
  funext a
  apply mixedComponent_ext ℂ
  intro i j
  simp only [Finset.sum_apply,map_sum,originalNegative,mixedComponent_inverse]
  exact negative_paper_component r a U Λ (i,j)

/-- The actual ORIGINAL QPoint polynomial field,read in both native
full tensor spaces;its scalar derivative is zero. -/
def originalPointValue (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) : GroupedInput r :=
  pairInput r (∑ h, a h • originalPositive r U Λ h) (∑ h, a h • originalNegative r U Λ h)

theorem originalPointValue_positive_component (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) (k : Coordinates (r + 4) r) :
    mixedComponent ℂ (r + 4) r k.1 k.2 (originalPointValue r U Λ a).1.1 =
      recordEvaluation U Λ (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (0,k)) := by
  change mixedComponent ℂ (r + 4) r k.1 k.2
    (∑ h, a h • originalPositive r U Λ h) = _
  simp only [map_sum,map_smul,originalPositive,mixedComponent_inverse]
  unfold OriginalRecordPointHorizontal.QPoint
  simp only [map_sum,map_smul,smul_eq_mul]

theorem originalPointValue_negative_component (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) (k : Coordinates r (r + 4)) :
    mixedComponent ℂ r (r + 4) k.1 k.2 (originalPointValue r U Λ a).1.2 =
      recordEvaluation U Λ (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (1,(k.2,k.1))) := by
  change mixedComponent ℂ r (r + 4) k.1 k.2
    (∑ h, a h • originalNegative r U Λ h) = _
  simp only [map_sum,map_smul,originalNegative,mixedComponent_inverse]
  unfold OriginalRecordPointHorizontal.QPoint
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem pairInput_sum {ι : Type*} (r : ℕ) (S : Finset ι)
    (P : ι → MixedInput ℂ (r + 4) r) (M : ι → MixedInput ℂ r (r + 4)) :
    (∑ i ∈ S, pairInput r (P i) (M i)) =
      pairInput r (∑ i ∈ S, P i) (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,ih]
    simp [pairInput]

/-- The manuscript's entire ordered grouped expansion of ORIGINAL Q,
using ONE finite support for both output spins and all directions.
All inputs retain order and scalar placement;no 1/d! or fidelity premise. -/
theorem actual_grouped_expansion (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) :
    (∑ v ∈ paperSupport r, groupedCoefficient (fun i : Fin v.length => v.get i) r a
      (fun i => originalGrouped U Λ (v.get i))) = originalPointValue r U Λ a := by
  classical
  simp_rw [groupedCoefficient_apply]
  rw [pairInput_sum]
  unfold originalPointValue
  apply congrArg₂ (pairInput r)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.smul_sum]
    apply congrArg (fun T => a h • T)
    simpa only [Finset.sum_apply] using congrFun (positive_paper_tensor r U Λ) h
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.smul_sum]
    apply congrArg (fun T => a h • T)
    simpa only [Finset.sum_apply] using congrFun (negative_paper_tensor r U Λ) h

theorem paperSupport_orders (r : ℕ) (v : List ℕ) (hv : v ∈ paperSupport r) :
    2 ≤ v.length ∧ (∑ i : Fin v.length, v.get i) + 2 * v.length = r + 3 := by
  classical
  exact (Finset.mem_filter.mp hv).2

/-- EVERY actual retained coefficient is the already bounded original
grouped multilinear map;the required degree/order hypotheses are DERIVED
from the actual support. Both constants are structural and positive. -/
theorem paperSupport_operator_bound (r : ℕ) (v : List ℕ) (hv : v ∈ paperSupport (r + 1)) :
    groupedOperatorNorm (fun i : Fin v.length => v.get i) (r + 1) ≤
      groupedBudget (fun i : Fin v.length => v.get i) r := by
  obtain ⟨hd,hw⟩ := paperSupport_orders (r + 1) v hv
  exact groupedOperatorNorm_bound (fun i : Fin v.length => v.get i) r hd hw

/-- Exact original-field reconstruction and its ALL-input coefficient
operator budget in one endpoint. This is the algebraic coefficient
boundary,not convergence/flows or completion of the paper. -/
theorem original_field_expansion_and_coefficient_budget (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) :
    (∑ v ∈ paperSupport (r + 1), groupedCoefficient (fun i : Fin v.length => v.get i)
      (r + 1) a (fun i => originalGrouped U Λ (v.get i))) =
        originalPointValue (r + 1) U Λ a ∧
      (∀ v ∈ paperSupport (r + 1),
        2 ≤ v.length ∧ (∑ i : Fin v.length, v.get i) + 2 * v.length = (r + 1) + 3 ∧
        groupedOperatorNorm (fun i : Fin v.length => v.get i) (r + 1) ≤
          groupedBudget (fun i : Fin v.length => v.get i) r) := by
  refine ⟨actual_grouped_expansion (r + 1) U Λ a,?_⟩
  intro v hv
  obtain ⟨hd,hw⟩ := paperSupport_orders (r + 1) v hv
  exact ⟨hd,hw,paperSupport_operator_bound r v hv⟩

end ProjectiveTwistorEinsteinGerms.NormalizedQGroupedPaperExpansion
end

