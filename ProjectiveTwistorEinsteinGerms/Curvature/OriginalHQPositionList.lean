module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerRecursion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHQPositionList

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OrderedWordExpansion OrderedCandidateWords OrderedSpencerLinear OrderedSpencerSource
open OrderedSpencerRecursion

private theorem multiply_word_right {σ : Type*} (P : Expansion σ) (w : List σ) :
    multiply P (word w) = P.map (fun t => (t.1, t.2 ++ w)) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rcases t with ⟨c, u⟩
    change (c * 1, u ++ w) :: multiply P (word w) =
      (c, u ++ w) :: P.map (fun t => (t.1, t.2 ++ w))
    rw [mul_one, ih]

private theorem multiply_atom_left {σ : Type*} (z : σ) (P : Expansion σ) :
    multiply (atom z) P = P.map (fun t => (t.1, z :: t.2)) := by
  simp only [multiply, atom, word, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    one_mul, List.singleton_append]

/-- EXACT native derivative LIST, enumerated by the ORIGINAL Fin positions.
Every zero term, repeated label, repeated word, sign and inner-term order
is retained. This is stronger than term membership or aggregate equality. -/
theorem wordDerivative_positions {σ : Type*} (D : σ → Expansion σ) (w : List σ) :
    wordDerivative D w = (List.finRange w.length).flatMap (fun v =>
      (D (w.get v)).map (fun inner =>
        (inner.1, w.take v.val ++ inner.2 ++ w.drop (v.val + 1)))) := by
  induction w with
  | nil => simp [wordDerivative]
  | cons z w ih =>
    rw [wordDerivative, multiply_word_right, multiply_atom_left, ih]
    simp [List.finRange_succ, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def]

/-- EXACT native full derive LIST. Outer-list, position-list and inner-list
orders are unchanged, with the literal original product of coefficients. -/
theorem derive_positions {σ : Type*} (D : σ → Expansion σ) (P : Expansion σ) :
    derive D P = P.flatMap (fun outer => (List.finRange outer.2.length).flatMap (fun v =>
      (D (outer.2.get v)).map (fun inner =>
        (outer.1 * inner.1, outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1))))) := by
  induction P with
  | nil => rfl
  | cons outer P ih =>
    change scale outer.1 (wordDerivative D outer.2) ++ derive D P = _
    rw [ih, wordDerivative_positions]
    simp only [scale, List.flatMap_cons, List.map_flatMap, List.map_map, Function.comp_def]

private theorem sum_flatMap_map {α β M : Type*} [AddCommMonoid M]
    (L : List α) (G : α → List β) (F : β → M) :
    ((L.flatMap G).map F).sum = (L.map (fun x => ((G x).map F).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- Lossless all-position additive accounting for ANY observation/cost.
No tensor norm, atomic mass or source witness is defined or assumed here.
Actual typed coefficient/source/mass instantiation remains separate. -/
theorem derive_positions_sum {σ M : Type*} [AddCommMonoid M]
    (D : σ → Expansion σ) (P : Expansion σ) (F : (ℂ × List σ) → M) :
    ((derive D P).map F).sum =
      (P.map (fun outer => ((List.finRange outer.2.length).map (fun v =>
        ((D (outer.2.get v)).map (fun inner =>
          F (outer.1 * inner.1,
            outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1)))).sum)).sum)).sum := by
  rw [derive_positions]
  simp only [sum_flatMap_map, List.map_map, Function.comp_def]

/-- The literal ORIGINAL finite-stage HQ source, before collection. -/
theorem original_HQ_positions (h k : Index) (n : ℕ) (q : ProjectionRow n) :
    derive (generator (stage n) k) (recursiveWord h n q) =
      (recursiveWord h n q).flatMap (fun outer =>
        (List.finRange outer.2.length).flatMap (fun v =>
          (generator (stage n) k (outer.2.get v)).map (fun inner =>
            (outer.1 * inner.1,
              outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1))))) :=
  derive_positions (generator (stage n) k) (recursiveWord h n q)

theorem original_HQ_sum {M : Type*} [AddCommMonoid M]
    (h k : Index) (n : ℕ) (q : ProjectionRow n) (F : (ℂ × List RecordVariable) → M) :
    ((derive (generator (stage n) k) (recursiveWord h n q)).map F).sum =
      ((recursiveWord h n q).map (fun outer =>
        ((List.finRange outer.2.length).map (fun v =>
          ((generator (stage n) k (outer.2.get v)).map (fun inner =>
            F (outer.1 * inner.1,
              outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1)))).sum)).sum)).sum :=
  derive_positions_sum (generator (stage n) k) (recursiveWord h n q) F

/-- Original positive HQ-K source: exact positional LIST and unchanged
full curvature K, independent Lambda, sign, scalar and summand order. -/
theorem original_positiveSource_positions (n : ℕ) (s : SourceCoordinates (n + 4) n) :
    positiveSource (stage n) n s =
      (recursiveWord s.1 n ((0 : Fin 2), s.2.2)).flatMap (fun outer =>
        (List.finRange outer.2.length).flatMap (fun v =>
          (generator (stage n) s.2.1 (outer.2.get v)).map (fun inner =>
            (outer.1 * inner.1,
              outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1))))) ++
        negate (KWord s.1 s.2.1 n ((0 : Fin 2), s.2.2)) := by
  rw [positiveSource, subtract, stage_diagonal n n s.1 ((0 : Fin 2), s.2.2) (Nat.le_refl n),
    derive_positions]

/-- Negative native component-count swap, with the SAME full K term
and EXACT original source list, including all zero/repeated terms. -/
theorem original_negativeSource_positions (n : ℕ) (s : SourceCoordinates n (n + 4)) :
    negativeSource (stage n) n s =
      (recursiveWord s.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1))).flatMap (fun outer =>
        (List.finRange outer.2.length).flatMap (fun v =>
          (generator (stage n) s.2.1 (outer.2.get v)).map (fun inner =>
            (outer.1 * inner.1,
              outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1))))) ++
        negate (KWord s.1 s.2.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1))) := by
  rw [negativeSource, subtract,
    stage_diagonal n n s.1 ((1 : Fin 2), (s.2.2.2, s.2.2.1)) (Nat.le_refl n), derive_positions]

/- The following accounting is on the SAME original M J-star coordinate
map. It does not assume a diagram/span witness or an atomic-mass bound. -/

/-- Entire typed Spencer output LIST: original source-coordinate order,
outer term, Fin position and inner term, followed by the unchanged K list.
All zero/repeated terms and the literal original linear coefficients remain. -/
def typedPositionExpansion {σ : Type*} (n m : ℕ)
    (D : SourceCoordinates n m → σ → Expansion σ)
    (P K : SourceCoordinates n m → Expansion σ)
    (k : OutputCoordinates (n + 1) (m + 1)) : Expansion σ :=
  (Finset.univ : Finset (SourceCoordinates n m)).toList.flatMap (fun s =>
    (P s).flatMap (fun outer => (List.finRange outer.2.length).flatMap (fun v =>
      (D s (outer.2.get v)).map (fun inner =>
        (spencerLinear n m (Pi.single s 1) k * (outer.1 * inner.1),
          outer.2.take v.val ++ inner.2 ++ outer.2.drop (v.val + 1))))) ++
      (K s).map (fun t => (spencerLinear n m (Pi.single s 1) k * (-1 * t.1), t.2)))

theorem spencerWords_source_positions {σ : Type*} (n m : ℕ)
    (D : SourceCoordinates n m → σ → Expansion σ)
    (P K : SourceCoordinates n m → Expansion σ)
    (k : OutputCoordinates (n + 1) (m + 1)) :
    spencerWords n m (fun s => subtract (derive (D s) (P s)) (K s)) k =
      typedPositionExpansion n m D P K k := by
  simp only [spencerWords, lift, finiteSum, subtract, negate, scale, derive_positions,
    List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    typedPositionExpansion]

def positiveTypedPositions (n : ℕ) (a : Index)
    (k : Coordinates (n + 4 + 1) (n + 1)) : RecordWords :=
  typedPositionExpansion (n + 4) n
    (fun s => generator (stage n) s.2.1)
    (fun s => recursiveWord s.1 n ((0 : Fin 2), s.2.2))
    (fun s => KWord s.1 s.2.1 n ((0 : Fin 2), s.2.2)) (a, k)

def negativeTypedPositions (n : ℕ) (a : Index)
    (k : Coordinates (n + 1) (n + 4 + 1)) : RecordWords :=
  typedPositionExpansion n (n + 4)
    (fun s => generator (stage n) s.2.1)
    (fun s => recursiveWord s.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1)))
    (fun s => KWord s.1 s.2.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1))) (a, k)

/-- The ACTUAL next positive recursive list, with no coefficient collection. -/
theorem original_positive_typed_positions (n : ℕ) (a : Index)
    (k : Coordinates (n + 4 + 1) (n + 1)) :
    recursiveWord a (n + 1) ((0 : Fin 2), k) = positiveTypedPositions n a k := by
  have hs : positiveSource (stage n) n = fun s =>
      subtract (derive (generator (stage n) s.2.1)
        (recursiveWord s.1 n ((0 : Fin 2), s.2.2)))
        (KWord s.1 s.2.1 n ((0 : Fin 2), s.2.2)) := by
    funext s
    rw [positiveSource, stage_diagonal n n s.1 ((0 : Fin 2), s.2.2) (Nat.le_refl n)]
  rw [positiveTypedPositions, ← spencerWords_source_positions, ← hs]
  simp only [recursiveWord, stage, dite_true, step, ite_true]

/-- Both negative component-count swaps are explicit and unchanged. -/
theorem original_negative_typed_positions (n : ℕ) (a : Index)
    (k : Coordinates (n + 1) (n + 4 + 1)) :
    recursiveWord a (n + 1) ((1 : Fin 2), (k.2, k.1)) = negativeTypedPositions n a k := by
  have hs : negativeSource (stage n) n = fun s =>
      subtract (derive (generator (stage n) s.2.1)
        (recursiveWord s.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1))))
        (KWord s.1 s.2.1 n ((1 : Fin 2), (s.2.2.2, s.2.2.1))) := by
    funext s
    rw [negativeSource,
      stage_diagonal n n s.1 ((1 : Fin 2), (s.2.2.2, s.2.2.1)) (Nat.le_refl n)]
  rw [negativeTypedPositions, ← spencerWords_source_positions, ← hs]
  have hc : (1 : Fin 2) ≠ 0 := by decide
  simp only [recursiveWord, stage, dite_true, step, hc, ite_false]

open ActualHorizontalQUpperProjection OriginalHorizontalQRecursion
open ActualSpencerComplementaryInverse ActualSpencerAdjoint OriginalUpperRowsTensorBridge
open ActualSpencerFullTensor

/-- Evaluation on arbitrary original free lists and independent Lambda
is the SAME original positive Q tensor component, at every rank n>=0. -/
theorem evaluate_positive_typed_positions (U : FreeLists ℂ) (Λ : ℂ) (n : ℕ) (a : Index)
    (k : Coordinates (n + 4 + 1) (n + 1)) :
    evaluate (recordAssignment U Λ) (positiveTypedPositions n a k) =
      mixedComponent ℂ (n + 4 + 1) (n + 1) k.1 k.2 (Qplus U Λ a (n + 1)) := by
  rw [← original_positive_typed_positions, OriginalOrderedSpencerStep.evaluate_record,
    aggregate_recursive]
  rw [Qplus, mixedComponent_inverse]

theorem evaluate_negative_typed_positions (U : FreeLists ℂ) (Λ : ℂ) (n : ℕ) (a : Index)
    (k : Coordinates (n + 1) (n + 4 + 1)) :
    evaluate (recordAssignment U Λ) (negativeTypedPositions n a k) =
      mixedComponent ℂ (n + 1) (n + 4 + 1) k.1 k.2 (Qminus U Λ a (n + 1)) := by
  rw [← original_negative_typed_positions, OriginalOrderedSpencerStep.evaluate_record,
    aggregate_recursive]
  rw [Qminus, mixedComponent_inverse]

/-- Exact actual M J-star(tau HQ-K) readback, with original signs,
normalization, every curvature slot and no source/span hypothesis. -/
theorem positive_typed_positions_actual_source (U : FreeLists ℂ) (Λ : ℂ) (n : ℕ) (a : Index)
    (k : Coordinates (n + 4 + 1) (n + 1)) :
    evaluate (recordAssignment U Λ) (positiveTypedPositions n a k) =
      mixedComponent ℂ (n + 4 + 1) (n + 1) k.1 k.2
        (MInput (n + 4) n (JAdjointInput (n + 4) n
          (tau (n + 4) n (doubleReadout (n + 4) n (HQplus U Λ n)) -
            doubleReadout (n + 4) n (Kplus U Λ n))) a) := by
  rw [evaluate_positive_typed_positions]
  exact congrArg (mixedComponent ℂ (n + 4 + 1) (n + 1) k.1 k.2)
    (congrFun (normalized_Qplus_recursion U Λ n) a)

theorem negative_typed_positions_actual_source (U : FreeLists ℂ) (Λ : ℂ) (n : ℕ) (a : Index)
    (k : Coordinates (n + 1) (n + 4 + 1)) :
    evaluate (recordAssignment U Λ) (negativeTypedPositions n a k) =
      mixedComponent ℂ (n + 1) (n + 4 + 1) k.1 k.2
        (MInput n (n + 4) (JAdjointInput n (n + 4)
          (tau n (n + 4) (doubleReadout n (n + 4) (HQminus U Λ n)) -
            doubleReadout n (n + 4) (Kminus U Λ n))) a) := by
  rw [evaluate_negative_typed_positions]
  exact congrArg (mixedComponent ℂ (n + 1) (n + 4 + 1) k.1 k.2)
    (congrFun (normalized_Qminus_recursion U Λ n) a)

end ProjectiveTwistorEinsteinGerms.OriginalHQPositionList
end
