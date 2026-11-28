module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalEvaluation
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalWordTensorReadback

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualIndependentTimeReadback

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedTypePartition
open OriginalOrderedCoefficient OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalFinalTypeCoefficient NormalizedQDegreeWeight
open OrderedCandidateWords OrderedSpencerLinear NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedOriginalReconstruction NormalizedQGroupedPaperExpansion NormalizedQPaperOperatorNorm
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalTimeCoefficients
open ActualOriginalFormalEvaluation
open scoped BigOperators

/-- Every occurrence has its own physical family;no diagonal coefficient inference. -/
theorem independent_word_read_ofFn {d : ℕ} (j : Fin d → ℕ) (x : Fin d → RecordVariable)
    (F : Fin d → Family) :
    (∑ c : Fin d → Fin 3, componentWordRead (choiceWord j c)
      (typedInputs j c (fun i => F i (j i))) (List.ofFn x)) =
      if ∀ i, recordOrder (x i) = j i then
        ∏ i, recordAssignment (freeFields (F i)) (scalarField (F i)) (x i) else 0 := by
  classical
  simp only [componentWordRead_ofFn]
  change (∑ c : Fin d → Fin 3, ∏ i, componentRead (typedVariable (j i) (c i))
    (typedProjection (j i) (c i) (F i (j i))) (x i)) = _
  have hs (i : Fin d) : (∑ c : Fin 3, componentRead (typedVariable (j i) c)
      (typedProjection (j i) c (F i (j i))) (x i)) =
      if recordOrder (x i) = j i then recordAssignment (freeFields (F i)) (scalarField (F i)) (x i) else 0 := by
    simpa only [originalGrouped_family] using
      sum_typedRead_original (freeFields (F i)) (scalarField (F i)) (j i) (x i)
  calc
    _ = ∏ i, ∑ c : Fin 3, componentRead (typedVariable (j i) c)
        (typedProjection (j i) c (F i (j i))) (x i) := by
      convert! (Fintype.prod_sum (fun i (c : Fin 3) => componentRead (typedVariable (j i) c)
        (typedProjection (j i) c (F i (j i))) (x i))).symm using 1
    _ = _ := by
      simp_rw [hs]
      by_cases h : ∀ i, recordOrder (x i) = j i
      · rw [ite_eq_left h]
        apply Finset.prod_congr rfl
        intro i _
        rw [ite_eq_left (h i)]
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact ite_eq_right hi

/-- The SAME ordered time allocations read the actual formal word coefficient. -/
theorem independent_time_word_filter {d : ℕ} (j : Fin d → ℕ) (T : ℕ → Family) (k : ℕ)
    (w : List RecordVariable) :
    (∑ ell ∈ allocations d k, ∑ c : Fin d → Fin 3, componentWordRead (choiceWord j c)
      (typedInputs j c (fun i => T (ell i) (j i))) w) =
      if orderWord w = List.ofFn j then wordTimeCoefficient T k w else 0 := by
  classical
  by_cases hl : w.length = d
  · subst d
    have hm : List.ofFn (fun i : Fin w.length => recordOrder (w.get i)) = orderWord w := by
      simpa only [orderWord,List.map_ofFn,Function.comp_def] using
        congrArg (List.map recordOrder) (List.ofFn_get w)
    have he : (∀ i : Fin w.length, recordOrder (w.get i) = j i) ↔ orderWord w = List.ofFn j := by
      constructor
      · intro h
        rw [← hm]
        exact congrArg List.ofFn (funext h)
      · intro h i
        exact congrFun (List.ofFn_injective (hm.trans h)) i
    calc
      _ = ∑ ell ∈ allocations w.length k, if ∀ i : Fin w.length, recordOrder (w.get i) = j i then
          ∏ i, recordAssignment (freeFields (T (ell i))) (scalarField (T (ell i))) (w.get i) else 0 := by
        apply Finset.sum_congr rfl
        intro ell _
        simpa only [List.ofFn_get] using independent_word_read_ofFn j w.get (fun i => T (ell i))
      _ = _ := by
        simp only [he]
        by_cases h : orderWord w = List.ofFn j
        · simp only [ite_eq_left h,wordTimeCoefficient]
        · simp only [ite_eq_right h,Finset.sum_const_zero]
  · have hz (ell : Fin d → ℕ) (c : Fin d → Fin 3) :
        componentWordRead (choiceWord j c) (typedInputs j c (fun i => T (ell i) (j i))) w = 0 := by
      apply componentWordRead_ne_type
      intro h
      apply hl
      simpa only [typeWord,List.length_map,List.length_ofFn] using congrArg List.length h
    have ho : orderWord w ≠ List.ofFn j := by
      intro h
      apply hl
      simpa only [orderWord,List.length_map,List.length_ofFn] using congrArg List.length h
    simp only [hz,Finset.sum_const_zero,ite_eq_right ho]

theorem wordMoment_finset_sum {ι : Type*} (P : RecordWords) (S : Finset ι)
    (F : ι → List RecordVariable → ℂ) :
    (∑ i ∈ S, wordMoment P (F i)) = wordMoment P (fun w => ∑ i ∈ S, F i w) := by
  induction P with
  | nil => simp [wordMoment]
  | cons t P ih =>
    change (∑ i ∈ S, (t.1 • F i t.2+wordMoment P (F i))) =
      t.1 • (∑ i ∈ S, F i t.2)+wordMoment P (fun w => ∑ i ∈ S, F i w)
    rw [Finset.sum_add_distrib,ih,Finset.smul_sum]

theorem wordMoment_general_order_filter (P : RecordWords) (v : List ℕ)
    (F : List RecordVariable → ℂ) :
    wordMoment P (fun w => if orderWord w = v then F w else 0) = wordMoment (orderPart v P) F := by
  classical
  induction P with
  | nil => rfl
  | cons t P ih =>
    change t.1 • (if orderWord t.2 = v then F t.2 else 0)+
      wordMoment P (fun w => if orderWord w = v then F w else 0) = _
    rw [ih]
    by_cases h : orderWord t.2 = v <;> simp [orderPart,wordMoment,h]

/-- Independent ordered tensor readback followed by time allocation,with all native multiplicities. -/
theorem grouped_time_component {d : ℕ} (j : Fin d → ℕ) (T : ℕ → Family) (k n m : ℕ)
    (P : Coordinates n m → RecordWords) (q : Coordinates n m) :
    (∑ ell ∈ allocations d k, ∑ c : Fin d → Fin 3,
      mixedComponent ℂ n m q.1 q.2 (orderedCoefficient (choiceWord j c) n m P
        (typedInputs j c (fun i => T (ell i) (j i))))) =
      wordMoment (orderPart (List.ofFn j) (P q)) (wordTimeCoefficient T k) := by
  classical
  simp_rw [orderedCoefficient_component_read]
  simp_rw [wordMoment_finite_sum]
  rw [wordMoment_finset_sum]
  calc
    _ = wordMoment (P q) (fun w => if orderWord w = List.ofFn j then wordTimeCoefficient T k w else 0) := by
      apply congrArg (wordMoment (P q))
      funext w
      exact independent_time_word_filter j T k w
    _ = _ := wordMoment_general_order_filter _ _ _

def positiveTimeRead (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates (r+4) r) (v : List ℕ) : ℂ :=
  ∑ ell ∈ allocations v.length k, mixedComponent ℂ (r+4) r q.1 q.2
    (positiveGroupedMap (fun i : Fin v.length => v.get i) r
      (fun i => T (ell i) (v.get i)) h)

def negativeTimeRead (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates r (r+4)) (v : List ℕ) : ℂ :=
  ∑ ell ∈ allocations v.length k, mixedComponent ℂ r (r+4) q.1 q.2
    (negativeGroupedMap (fun i : Fin v.length => v.get i) r
      (fun i => T (ell i) (v.get i)) h)

theorem positiveTimeRead_orderPart (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates (r+4) r) (v : List ℕ) :
    positiveTimeRead T k h r q v = wordMoment
      (orderPart v (NormalizedSpencerCore.recursiveWord h r (0,q))) (wordTimeCoefficient T k) := by
  classical
  unfold positiveTimeRead
  simp_rw [positiveGroupedMap_apply,Finset.sum_apply,map_sum]
  have ht := grouped_time_component v.get T k (r+4) r
    (fun s => NormalizedSpencerCore.recursiveWord h r (0,s)) q
  rw [List.ofFn_get] at ht
  exact ht

theorem negativeTimeRead_orderPart (T : ℕ → Family) (k : ℕ) (h : Index) (r : ℕ)
    (q : Coordinates r (r+4)) (v : List ℕ) :
    negativeTimeRead T k h r q v = wordMoment
      (orderPart v (NormalizedSpencerCore.recursiveWord h r (1,(q.2,q.1)))) (wordTimeCoefficient T k) := by
  classical
  unfold negativeTimeRead
  simp_rw [negativeGroupedMap_apply,Finset.sum_apply,map_sum]
  have ht := grouped_time_component v.get T k r (r+4)
    (fun s => NormalizedSpencerCore.recursiveWord h r (1,(s.2,s.1))) q
  rw [List.ofFn_get] at ht
  exact ht

end ProjectiveTwistorEinsteinGerms.ActualIndependentTimeReadback
end
