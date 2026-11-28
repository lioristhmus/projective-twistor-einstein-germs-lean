module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedCoefficientBounds
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPaperOrderedLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQGroupedOriginalReconstruction

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalFinalTypeCoefficient OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open NormalizedQDegreeWeight NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQPaperOperatorNorm OrderedSpencerLinear OrderedCandidateWords
open scoped BigOperators

/-- Native component reading keeps the original full type and scalar.
No diagonal extension or independent-coefficient equality is inferred. -/
theorem componentRead_original (U : FreeLists ℂ) (Λ : ℂ) (z x : RecordVariable) :
    componentRead z (originalInput U Λ z) x =
      if recordType x = recordType z then recordAssignment U Λ x else 0 := by
  classical
  by_cases h : recordType x = recordType z
  · obtain ⟨s,rfl⟩ := (componentVariable_fibre_iff z x).mpr h
    rw [componentRead_componentVariable,ite_eq_left (recordType_componentVariable z s)]
    exact (componentVariable_assignment U Λ z s).symm
  · rw [ite_eq_right h]
    unfold componentRead
    apply Finset.sum_eq_zero
    intro s _
    apply ite_eq_right
    intro he
    exact h ((congrArg recordType he).trans (recordType_componentVariable z s))

theorem componentRead_zero (z x : RecordVariable) : componentRead z 0 x = 0 := by
  classical
  simp [componentRead]

theorem typedRead_original (U : FreeLists ℂ) (Λ : ℂ) (j : ℕ) (c : Fin 3)
    (x : RecordVariable) :
    componentRead (typedVariable j c) (typedProjection j c (originalGrouped U Λ j)) x =
      if (c ≠ 2 ∨ j = 0) ∧ recordType x = recordType (typedVariable j c)
      then recordAssignment U Λ x else 0 := by
  classical
  by_cases hc : c ≠ 2 ∨ j = 0
  · rw [typedProjection_original U Λ j c hc,componentRead_original]
    simp only [hc,true_and]
  · have he : c = 2 := by tauto
    have hj : j ≠ 0 := by tauto
    subst c
    rw [typedProjection_inactive j hj,componentRead_zero]
    simp only [hj,ne_eq,not_true_eq_false,false_or,false_and,ite_false]

/-- Summing the three ACTUAL grouped projections reads precisely the
original record component of this order. Scalar is available only at zero. -/
theorem sum_typedRead_original (U : FreeLists ℂ) (Λ : ℂ) (j : ℕ) (x : RecordVariable) :
    (∑ c : Fin 3, componentRead (typedVariable j c)
      (typedProjection j c (originalGrouped U Λ j)) x) =
      if recordOrder x = j then recordAssignment U Λ x else 0 := by
  classical
  simp_rw [typedRead_original]
  rcases x with u | ⟨t,c,k⟩
  · cases u
    by_cases hj : j = 0
    · subst j
      simp [Fin.sum_univ_succ,typedVariable,recordType,recordOrder,typeOrder]
    · simp [Fin.sum_univ_succ,typedVariable,recordType,recordOrder,typeOrder,hj,eq_comm]
  · fin_cases c <;> by_cases ht : t = j
    all_goals simp_all [Fin.sum_univ_succ,typedVariable,recordType,recordOrder,typeOrder]

def orderWord (w : List RecordVariable) : List ℕ := w.map recordOrder

/-- Independent choices at each original occurrence distribute exactly.
Repeated labels stay distinct positions;there is no symmetrization factor. -/
theorem word_read_ofFn {d : ℕ} (j : Fin d → ℕ) (x : Fin d → RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) :
    (∑ c : Fin d → Fin 3, componentWordRead (choiceWord j c)
      (typedInputs j c (fun i => originalGrouped U Λ (j i))) (List.ofFn x)) =
      if ∀ i, recordOrder (x i) = j i
      then wordValue (recordAssignment U Λ) (List.ofFn x) else 0 := by
  classical
  simp only [componentWordRead_ofFn]
  change (∑ c : Fin d → Fin 3, ∏ i, componentRead (typedVariable (j i) (c i))
    (typedProjection (j i) (c i) (originalGrouped U Λ (j i))) (x i)) = _
  calc
    _ = ∏ i, ∑ tag : Fin 3, componentRead (typedVariable (j i) tag)
        (typedProjection (j i) tag (originalGrouped U Λ (j i))) (x i) := by
      convert! (Fintype.prod_sum (fun i (tag : Fin 3) => componentRead
        (typedVariable (j i) tag) (typedProjection (j i) tag (originalGrouped U Λ (j i)))
          (x i))).symm using 1
    _ = _ := by
      simp_rw [sum_typedRead_original]
      by_cases h : ∀ i, recordOrder (x i) = j i
      · rw [ite_eq_left h,wordValue_ofFn]
        apply Finset.prod_congr rfl
        intro i _
        exact ite_eq_left (h i)
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact ite_eq_right hi

/-- ALL literal words,including wrong arity and zero-degree terms. -/
theorem word_read_sum {d : ℕ} (j : Fin d → ℕ) (w : List RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) :
    (∑ c : Fin d → Fin 3, componentWordRead (choiceWord j c)
      (typedInputs j c (fun i => originalGrouped U Λ (j i))) w) =
      if orderWord w = List.ofFn j then wordValue (recordAssignment U Λ) w else 0 := by
  classical
  by_cases hl : w.length = d
  · subst d
    have hm : List.ofFn (fun i : Fin w.length => recordOrder (w.get i)) = orderWord w := by
      simpa only [orderWord,List.map_ofFn,Function.comp_def] using
        congrArg (List.map recordOrder) (List.ofFn_get w)
    have he : (∀ i : Fin w.length, recordOrder (w.get i) = j i) ↔
        orderWord w = List.ofFn j := by
      constructor
      · intro h
        rw [← hm]
        exact congrArg List.ofFn (funext h)
      · intro h i
        exact congrFun (List.ofFn_injective (hm.trans h)) i
    calc
      _ = if ∀ i : Fin w.length, recordOrder (w.get i) = j i
          then wordValue (recordAssignment U Λ) w else 0 := by
        simpa only [List.ofFn_get] using word_read_ofFn j w.get U Λ
      _ = _ := by simp only [he]
  · have hr (c : Fin d → Fin 3) :
        componentWordRead (choiceWord j c)
          (typedInputs j c (fun i => originalGrouped U Λ (j i))) w = 0 := by
      apply componentWordRead_ne_type
      intro he
      apply hl
      simpa only [typeWord,List.length_map,List.length_ofFn] using congrArg List.length he
    have ho : orderWord w ≠ List.ofFn j := by
      intro he
      apply hl
      simpa only [orderWord,List.length_map,List.length_ofFn] using congrArg List.length he
    simp only [hr,Finset.sum_const_zero,ite_eq_right ho]

def orderPart (v : List ℕ) (P : RecordWords) : RecordWords := by
  classical
  exact P.filter (fun t => decide (orderWord t.2 = v))

def orderSupport (P : RecordWords) : Finset (List ℕ) := by
  classical
  exact (P.map (fun t => orderWord t.2)).toFinset

theorem wordMoment_finite_sum {ι : Type*} [Fintype ι]
    (P : RecordWords) (F : ι → List RecordVariable → ℂ) :
    (∑ i, wordMoment P (F i)) = wordMoment P (fun w => ∑ i, F i w) := by
  induction P with
  | nil => simp [wordMoment]
  | cons t P ih =>
    change (∑ i, (t.1 • F i t.2 + wordMoment P (F i))) =
      t.1 • (∑ i, F i t.2) + wordMoment P (fun w => ∑ i, F i w)
    rw [Finset.sum_add_distrib,ih,Finset.smul_sum]

theorem wordMoment_order_filter (P : RecordWords) (f : RecordVariable → ℂ) (v : List ℕ) :
    wordMoment P (fun w => if orderWord w = v then wordValue f w else 0) =
      evaluate f (orderPart v P) := by
  classical
  induction P with
  | nil => rfl
  | cons t P ih =>
    change t.1 • (if orderWord t.2 = v then wordValue f t.2 else 0) +
      wordMoment P (fun w => if orderWord w = v then wordValue f w else 0) = _
    rw [ih]
    by_cases h : orderWord t.2 = v <;> simp [orderPart,evaluate,h,smul_eq_mul]

/-- The ACTUAL sum of typed full multilinear coefficients,at original
grouped inputs,equals exactly its ordered-order native LIST fibre. -/
theorem grouped_coefficient_component {d : ℕ} (j : Fin d → ℕ) (n m : ℕ)
    (P : Coordinates n m → RecordWords) (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates n m) :
    (∑ c : Fin d → Fin 3, mixedComponent ℂ n m k.1 k.2
      (orderedCoefficient (choiceWord j c) n m P
        (typedInputs j c (fun i => originalGrouped U Λ (j i))))) =
      evaluate (recordAssignment U Λ) (orderPart (List.ofFn j) (P k)) := by
  simp_rw [orderedCoefficient_component_read]
  rw [wordMoment_finite_sum]
  simp_rw [word_read_sum]
  exact wordMoment_order_filter (P k) (recordAssignment U Λ) (List.ofFn j)

theorem positive_order_part {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates (r + 4) (r)) :
    mixedComponent ℂ (r + 4) (r) k.1 k.2
      (positiveGroupedMap j r (fun i => originalGrouped U Λ (j i)) a) =
      evaluate (recordAssignment U Λ)
        (orderPart (List.ofFn j) (NormalizedSpencerCore.recursiveWord a r (0,k))) := by
  rw [positiveGroupedMap_apply,Finset.sum_apply,map_sum]
  exact grouped_coefficient_component j (r + 4) (r)
    (fun s => NormalizedSpencerCore.recursiveWord a r (0,s)) U Λ k

theorem negative_order_part {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates (r) (r + 4)) :
    mixedComponent ℂ (r) (r + 4) k.1 k.2
      (negativeGroupedMap j r (fun i => originalGrouped U Λ (j i)) a) =
      evaluate (recordAssignment U Λ)
        (orderPart (List.ofFn j) (NormalizedSpencerCore.recursiveWord a r (1,(k.2,k.1)))) := by
  rw [negativeGroupedMap_apply,Finset.sum_apply,map_sum]
  exact grouped_coefficient_component j (r) (r + 4)
    (fun s => NormalizedSpencerCore.recursiveWord a r (1,(s.2,s.1))) U Λ k

private theorem sum_parts_of_cover (S : Finset (List ℕ)) (P : RecordWords)
    (f : RecordVariable → ℂ) (hc : ∀ t ∈ P, orderWord t.2 ∈ S) :
    (∑ v ∈ S, evaluate f (orderPart v P)) = evaluate f P := by
  classical
  revert hc
  induction P with
  | nil => intro _; simp [orderPart,evaluate]
  | cons t P ih =>
    intro hc
    have ht : orderWord t.2 ∈ S := hc t List.mem_cons_self
    have htail := ih (fun u hu => hc u (List.mem_cons_of_mem t hu))
    have hs (v : List ℕ) : evaluate f (orderPart v (t :: P)) =
        (if orderWord t.2 = v then t.1 * wordValue f t.2 else 0) +
          evaluate f (orderPart v P) := by
      by_cases h : orderWord t.2 = v <;> simp [orderPart,evaluate,h,smul_eq_mul]
    simp_rw [hs]
    rw [Finset.sum_add_distrib,htail]
    have hhead : (∑ v ∈ S, if orderWord t.2 = v then t.1 * wordValue f t.2 else 0) =
        t.1 * wordValue f t.2 := by simp [eq_comm,ht]
    rw [hhead]
    rfl

/-- Exhaustive finite partition by ALL ordered order words,without
canceling entries,sorting inputs,or assuming nonzero coefficients. -/
theorem sum_orderParts (P : RecordWords) (f : RecordVariable → ℂ) :
    (∑ v ∈ orderSupport P, evaluate f (orderPart v P)) = evaluate f P := by
  classical
  apply sum_parts_of_cover
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- Every rank and all original complex free lists/independent scalar:
ALL actual grouped coefficients reconstruct ORIGINAL positive QRecord. -/
theorem positive_original_Q_reconstruction (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates (r + 4) (r)) :
    (∑ v ∈ orderSupport (NormalizedSpencerCore.recursiveWord a r (0,k)),
      mixedComponent ℂ (r + 4) (r) k.1 k.2
        (positiveGroupedMap (fun i : Fin v.length => v.get i) r
          (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (0,k)) := by
  simp_rw [positive_order_part,List.ofFn_get]
  exact (sum_orderParts (NormalizedSpencerCore.recursiveWord a r (0,k))
    (recordAssignment U Λ)).trans
      (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (0,k))

/-- Every rank and all original complex free lists/independent scalar:
ALL actual grouped coefficients reconstruct ORIGINAL negative QRecord. -/
theorem negative_original_Q_reconstruction (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates (r) (r + 4)) :
    (∑ v ∈ orderSupport (NormalizedSpencerCore.recursiveWord a r (1,(k.2,k.1))),
      mixedComponent ℂ (r) (r + 4) k.1 k.2
        (negativeGroupedMap (fun i : Fin v.length => v.get i) r
          (fun i => originalGrouped U Λ (v.get i)) a)) =
      recordEvaluation U Λ (QRecord a r (1,(k.2,k.1))) := by
  simp_rw [negative_order_part,List.ofFn_get]
  exact (sum_orderParts (NormalizedSpencerCore.recursiveWord a r (1,(k.2,k.1)))
    (recordAssignment U Λ)).trans
      (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (1,(k.2,k.1)))

end ProjectiveTwistorEinsteinGerms.NormalizedQGroupedOriginalReconstruction
end

