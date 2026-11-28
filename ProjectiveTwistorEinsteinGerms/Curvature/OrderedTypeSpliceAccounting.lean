module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQDegreeWeight
public import ProjectiveTwistorEinsteinGerms.Spinor.InlineCoefficientTransport
public import Mathlib.Data.List.TakeDrop

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedTypeSpliceAccounting

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition InlineCoefficientTransport
open NormalizedSpencerCoefficientRecurrence NormalizedQDegreeWeight
open scoped BigOperators

/-- Exactly the existing final-type equality used by the actual transfer. -/
abbrev Matched {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable) : Prop :=
  List.ofFn (fun i => recordType (z i)) =
    List.ofFn (fun i => recordType (wordAt v outer inner i))

private theorem splice_prefix {ι : Type*} (pre inner suf : List ι) :
    (pre ++ inner ++ suf).take pre.length = pre := by
  induction pre with
  | nil => rfl
  | cons x pre _ => simp

private theorem splice_interval {ι : Type*} (pre inner suf : List ι) :
    ((pre ++ inner ++ suf).drop pre.length).take inner.length = inner := by
  induction pre with
  | nil => simp
  | cons x pre _ => simp

private theorem splice_suffix {ι : Type*} (pre inner suf : List ι) :
    (pre ++ inner ++ suf).drop (pre.length + inner.length) = suf := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
      have he : (x :: pre).length + inner.length = (pre.length + inner.length) + 1 := by
        simp only [List.length_cons]
        omega
      rw [he]
      change (pre ++ inner ++ suf).drop (pre.length + inner.length) = suf
      exact ih

private theorem original_outer_split {ι : Type*} {a : ℕ}
    (outer : Fin (a + 1) → ι) (v : Fin (a + 1)) :
    List.ofFn outer = (List.ofFn outer).take v.val ++ [outer v] ++
      (List.ofFn outer).drop (v.val + 1) := by
  have hi : v.val < (List.ofFn outer).length := by simpa using v.isLt
  have h : (List.ofFn outer).take v.val ++ (List.ofFn outer).drop v.val = List.ofFn outer :=
    List.take_append_drop _ _
  rw [List.drop_eq_getElem_cons hi] at h
  simpa only [List.getElem_ofFn, List.singleton_append, List.append_assoc] using h.symm

private theorem wordAt_map {ι κ : Type*} {a b : ℕ} (f : ι → κ)
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (v : Fin (a + 1)) (j : Fin (a + b)) :
    wordAt v (fun i => f (outer i)) (fun i => f (inner i)) j = f (wordAt v outer inner j) :=
  congrFun (InlineCoefficientTransport.append_map (fun i => outer (v.succAbove i)) inner f)
    ((InlineOccurrenceOrder.equiv v).symm j)

/-- A literal ordered TYPE LIST splice, retaining every occurrence. -/
theorem type_word_splice {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) :
    List.ofFn (fun i => recordType (wordAt v outer inner i)) =
      (List.ofFn (fun i => recordType (outer i))).take v.val ++
      List.ofFn (fun i => recordType (inner i)) ++
      (List.ofFn (fun i => recordType (outer i))).drop (v.val + 1) := by
  calc
    _ = List.ofFn (wordAt v (fun i => recordType (outer i)) (fun i => recordType (inner i))) := by
      apply congrArg List.ofFn
      funext j
      exact (wordAt_map recordType outer inner v j).symm
    _ = _ := wordAt_list v (fun i => recordType (outer i)) (fun i => recordType (inner i))

theorem matched_degree {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) : d = a + b := by
  simpa only [List.length_ofFn] using congrArg List.length h

theorem matched_prefix {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) :
    (List.ofFn (fun i => recordType (z i))).take v.val =
      (List.ofFn (fun i => recordType (outer i))).take v.val := by
  have hp : ((List.ofFn (fun i => recordType (outer i))).take v.val).length = v.val := by
    simp only [List.length_take, List.length_ofFn]
    omega
  rw [h.trans (type_word_splice outer inner v)]
  simpa only [hp] using splice_prefix
    ((List.ofFn (fun i => recordType (outer i))).take v.val)
    (List.ofFn (fun i => recordType (inner i)))
    ((List.ofFn (fun i => recordType (outer i))).drop (v.val + 1))

/-- Given the original position and inner degree,the matched final word
determines the inner types as ONE contiguous interval. -/
theorem matched_inner_interval {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) :
    ((List.ofFn (fun i => recordType (z i))).drop v.val).take b =
      List.ofFn (fun i => recordType (inner i)) := by
  have hp : ((List.ofFn (fun i => recordType (outer i))).take v.val).length = v.val := by
    simp only [List.length_take, List.length_ofFn]
    omega
  rw [h.trans (type_word_splice outer inner v)]
  simpa only [hp, List.length_ofFn] using splice_interval
    ((List.ofFn (fun i => recordType (outer i))).take v.val)
    (List.ofFn (fun i => recordType (inner i)))
    ((List.ofFn (fun i => recordType (outer i))).drop (v.val + 1))

theorem matched_suffix {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) :
    (List.ofFn (fun i => recordType (z i))).drop (v.val + b) =
      (List.ofFn (fun i => recordType (outer i))).drop (v.val + 1) := by
  have hp : ((List.ofFn (fun i => recordType (outer i))).take v.val).length = v.val := by
    simp only [List.length_take, List.length_ofFn]
    omega
  rw [h.trans (type_word_splice outer inner v)]
  simpa only [hp, List.length_ofFn] using splice_suffix
    ((List.ofFn (fun i => recordType (outer i))).take v.val)
    (List.ofFn (fun i => recordType (inner i)))
    ((List.ofFn (fun i => recordType (outer i))).drop (v.val + 1))

theorem matched_outer_reconstruction {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) :
    List.ofFn (fun i => recordType (outer i)) =
      (List.ofFn (fun i => recordType (z i))).take v.val ++ [recordType (outer v)] ++
      (List.ofFn (fun i => recordType (z i))).drop (v.val + b) := by
  rw [matched_prefix outer inner v z h, matched_suffix outer inner v z h]
  exact original_outer_split (fun i => recordType (outer i)) v

/-- Two matched decompositions at the same position/degree/selected type
have the SAME ordered outer and inner type lists;duplicates are not quotiented. -/
theorem matched_types_unique {a b d : ℕ}
    (outer outer' : Fin (a + 1) → RecordVariable) (inner inner' : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) (h' : Matched outer' inner' v z)
    (hs : recordType (outer v) = recordType (outer' v)) :
    List.ofFn (fun i => recordType (outer i)) = List.ofFn (fun i => recordType (outer' i)) ∧
    List.ofFn (fun i => recordType (inner i)) = List.ofFn (fun i => recordType (inner' i)) := by
  constructor
  · rw [matched_outer_reconstruction outer inner v z h,
      matched_outer_reconstruction outer' inner' v z h', hs]
  · exact (matched_inner_interval outer inner v z h).symm.trans
      (matched_inner_interval outer' inner' v z h')

def typeOrders : List RecordType → ℕ
  | [] => 0
  | x :: xs => typeOrder x + typeOrders xs

theorem typeOrders_append (u v : List RecordType) :
    typeOrders (u ++ v) = typeOrders u + typeOrders v := by
  induction u with
  | nil => simp [typeOrders]
  | cons x xs ih => simp [typeOrders, ih, Nat.add_assoc]

theorem typeOrders_inputs {d : ℕ} (z : Fin d → RecordVariable) :
    typeOrders (List.ofFn (fun i => recordType (z i))) = ∑ i, recordOrder (z i) := by
  induction d with
  | zero => simp [typeOrders]
  | succ d ih =>
      simpa only [List.ofFn_succ, typeOrders, Fin.sum_univ_succ, recordOrder] using
        congrArg (fun n => recordOrder (z 0) + n) (ih (fun i => z i.succ))

def typeFactorials : List RecordType → ℕ
  | [] => 1
  | x :: xs => (typeOrder x).factorial * typeFactorials xs

theorem typeFactorials_append (u v : List RecordType) :
    typeFactorials (u ++ v) = typeFactorials u * typeFactorials v := by
  induction u with
  | nil => simp [typeFactorials]
  | cons x xs ih => simp [typeFactorials, ih, Nat.mul_assoc]

theorem typeFactorials_inputs {d : ℕ} (z : Fin d → RecordVariable) :
    typeFactorials (List.ofFn (fun i => recordType (z i))) = ∏ i, (recordOrder (z i)).factorial := by
  induction d with
  | zero => simp [typeFactorials]
  | succ d ih =>
      simpa only [List.ofFn_succ, typeFactorials, Fin.prod_univ_succ, recordOrder] using
        congrArg (fun n => (recordOrder (z 0)).factorial * n) (ih (fun i => z i.succ))

theorem matched_order_balance {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (t : ℕ) (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (h : Matched outer inner v z) :
    (∑ i, recordOrder (z i)) + t = (∑ i, recordOrder (outer i)) + (∑ i, recordOrder (inner i)) := by
  have ho := congrArg typeOrders (original_outer_split (fun i => recordType (outer i)) v)
  have hz := congrArg typeOrders (h.trans (type_word_splice outer inner v))
  simp only [typeOrders_append, typeOrders, Nat.add_zero, htype, typeOrder] at ho hz
  rw [typeOrders_inputs] at ho hz
  rw [typeOrders_inputs] at hz
  omega

/-- Exact factorial product conservation,including scalar0!=1. -/
theorem matched_factorial_balance {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (t : ℕ) (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (h : Matched outer inner v z) :
    (∏ i, (recordOrder (z i)).factorial) * t.factorial =
      (∏ i, (recordOrder (outer i)).factorial) * (∏ i, (recordOrder (inner i)).factorial) := by
  have ho := congrArg typeFactorials (original_outer_split (fun i => recordType (outer i)) v)
  have hz := congrArg typeFactorials (h.trans (type_word_splice outer inner v))
  simp only [typeFactorials_append, typeFactorials, Nat.mul_one, htype, typeOrder] at ho hz
  rw [typeFactorials_inputs] at ho hz
  rw [typeFactorials_inputs] at hz
  rw [ho, hz]
  ring

theorem matched_positive_inner_rank {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) (t : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) (ab : Index)
    (hn : positiveCoefficient inner t V ab ≠ 0) :
    t = typeOrders (((List.ofFn (fun i => recordType (z i))).drop v.val).take b) + 2 * b - 3 := by
  rw [matched_inner_interval outer inner v z h, typeOrders_inputs]
  have hw := (positive_degree_weight inner t V ab hn).2
  omega

theorem matched_negative_inner_rank {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) (t : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) (ab : Index)
    (hn : negativeCoefficient inner t V ab ≠ 0) :
    t = typeOrders (((List.ofFn (fun i => recordType (z i))).drop v.val).take b) + 2 * b - 3 := by
  rw [matched_inner_interval outer inner v z h, typeOrders_inputs]
  have hw := (negative_degree_weight inner t V ab hn).2
  omega

/-- The corresponding rank identity directly from a nonzero ACTUAL
component-word coefficient,as supplied by the native position gates. -/
theorem matched_word_inner_rank {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) (t : ℕ) (row : ProjectionRow t) (ab : Index)
    (s : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1))
    (hn : wordCoefficient (NormalizedSpencerCore.recursiveWord ab t row) (componentWord inner s) ≠ 0) :
    t = typeOrders (((List.ofFn (fun i => recordType (z i))).drop v.val).take b) + 2 * b - 3 := by
  rw [matched_inner_interval outer inner v z h, typeOrders_inputs]
  have hg := NormalizedQCoefficientRankGates.normalized_word_gates inner t row ab s hn
  have hv := input_valence_orders inner
  omega

/-- For fixed final word,position,inner arity and intermediate chirality,
there is at most ONE contributing pair of ordered input TYPE lists.
The selected rank is derived from actual nonzero inner word coefficients. -/
theorem matched_rank_chirality_unique {a b d : ℕ}
    (outer outer' : Fin (a + 1) → RecordVariable) (inner inner' : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (h : Matched outer inner v z) (h' : Matched outer' inner' v z)
    (t t' : ℕ) (c : Fin 2)
    (ht : recordType (outer v) = .inr (t, c))
    (ht' : recordType (outer' v) = .inr (t', c))
    (q : ProjectionRow t) (q' : ProjectionRow t') (ab ab' : Index)
    (s : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1))
    (s' : ∀ i, Fin (leftValence (inner' i) + 1) × Fin (rightValence (inner' i) + 1))
    (hn : wordCoefficient (NormalizedSpencerCore.recursiveWord ab t q) (componentWord inner s) ≠ 0)
    (hn' : wordCoefficient (NormalizedSpencerCore.recursiveWord ab' t' q') (componentWord inner' s') ≠ 0) :
    List.ofFn (fun i => recordType (outer i)) = List.ofFn (fun i => recordType (outer' i)) ∧
    List.ofFn (fun i => recordType (inner i)) = List.ofFn (fun i => recordType (inner' i)) ∧ t = t' := by
  have he : t = t' := (matched_word_inner_rank outer inner v z h t q ab s hn).trans
    (matched_word_inner_rank outer' inner' v z h' t' q' ab' s' hn').symm
  have hs : recordType (outer v) = recordType (outer' v) := by rw [ht, ht', he]
  obtain ⟨ho, hi⟩ := matched_types_unique outer outer' inner inner' v z h h' hs
  exact ⟨ho, hi, he⟩

end ProjectiveTwistorEinsteinGerms.OrderedTypeSpliceAccounting
end
