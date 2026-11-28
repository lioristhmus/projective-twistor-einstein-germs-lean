module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedTypePartition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKCoefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedBinaryTensorCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient
open scoped BigOperators

/-- Linear reading of a literal weighted word LIST. The body is definitionally
the same as OriginalPositionListCoefficient.wordMoment, without a dependency
on position substitution or a change of coefficient order, signs or multiplicity. -/
def wordMoment {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P : Expansion RecordVariable) (F : List RecordVariable → M) : M :=
  (P.map (fun t => t.1 • F t.2)).sum

private theorem coefficient_cons (t : ℂ × List RecordVariable)
    (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (t :: P) w = (if t.2 = w then t.1 else 0) + wordCoefficient P w := by
  classical
  rfl

/-- Reconstruction from literal word coefficients for arbitrary finite
linear word observations. No component grouping or cancellation premise. -/
theorem wordMoment_basisRead {β M : Type*} [Fintype β]
    [AddCommMonoid M] [Module ℂ M]
    (b : β → List RecordVariable) (P : Expansion RecordVariable) (f : β → M) :
    wordMoment P (fun w => ∑ s, if w = b s then f s else 0) =
      ∑ s, wordCoefficient P (b s) • f s := by
  classical
  induction P with
  | nil => simp [wordMoment, wordCoefficient]
  | cons t P ih =>
    change t.1 • (∑ s, if t.2 = b s then f s else 0) +
        wordMoment P (fun w => ∑ s, if w = b s then f s else 0) = _
    rw [ih]
    simp only [coefficient_cons, add_smul, Finset.sum_add_distrib]
    apply congrArg (fun head : M => head + ∑ s, wordCoefficient P (b s) • f s)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp

/-- Read one original component label on a full tensor of its declared
original type. Labels of other types have zero contribution. -/
def componentRead (z : RecordVariable)
    (V : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable) : ℂ := by
  classical
  exact ∑ s : Fin (leftValence z + 1) × Fin (rightValence z + 1),
    if x = componentVariable z s then
      mixedComponent ℂ (leftValence z) (rightValence z) s.1 s.2 V else 0

theorem componentRead_componentVariable (z : RecordVariable)
    (V : MixedInput ℂ (leftValence z) (rightValence z))
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    componentRead z V (componentVariable z s) =
      mixedComponent ℂ (leftValence z) (rightValence z) s.1 s.2 V := by
  classical
  simp [componentRead, (componentVariable_injective z).eq_iff]

/-- Read a literal original word on independent full tensor inputs at
the SAME ordered occurrences. Unmatched words contribute zero. -/
def componentWordRead {a : ℕ} (z : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (w : List RecordVariable) : ℂ := by
  classical
  exact ∑ s : (∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)),
    if w = componentWord z s then coordinateProduct z s V else 0

theorem componentWordRead_componentWord {a : ℕ} (z : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) :
    componentWordRead z V (componentWord z s) = coordinateProduct z s V := by
  classical
  simp [componentWordRead, (componentWord_injective z).eq_iff]

/-- Full independent-input word reading is the product of the actual
original occurrence component reads. All arities, including zero, are
covered. No polarization, factorial or component rescaling occurs. -/
theorem componentWordRead_ofFn {a : ℕ} (z x : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    componentWordRead z V (List.ofFn x) = ∏ i, componentRead (z i) (V i) (x i) := by
  classical
  unfold componentWordRead componentRead
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : ∀ i, x i = componentVariable (z i) (s i)
  · have hw : List.ofFn x = componentWord z s := congrArg List.ofFn (funext h)
    rw [ite_eq_left hw]
    change (∏ i, mixedComponent ℂ (leftValence (z i)) (rightValence (z i))
      (s i).1 (s i).2 (V i)) = _
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (h i)]
  · have hw : List.ofFn x ≠ componentWord z s := by
      intro he
      exact h (fun i => congrFun (List.ofFn_injective he) i)
    rw [ite_eq_right hw]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

/-- The SAME existing original full tensor coefficient, read as a
linear observation of its native weighted LIST on EVERY independent V. -/
theorem orderedCoefficient_component_read {a : ℕ} (z : Fin a → RecordVariable)
    (n m : ℕ) (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j (orderedCoefficient z n m P V) =
      wordMoment (P (i, j)) (componentWordRead z V) := by
  rw [orderedCoefficient_component]
  exact (wordMoment_basisRead (componentWord z) (P (i, j))
    (fun s => coordinateProduct z s V)).symm


/-- Independent full-input reading is zero outside its exact arity. -/
theorem componentWordRead_length_zero {a : ℕ} (z : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (w : List RecordVariable) (h : w.length ≠ a) : componentWordRead z V w = 0 := by
  classical
  unfold componentWordRead
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro he
  apply h
  simpa only [componentWord, List.length_ofFn] using congrArg List.length he

/-- Two occurrence positions stay independent, including identical labels. -/
theorem componentWordRead_two (z : Fin 2 → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (w : List RecordVariable) :
    componentWordRead z V w =
      NormalizedKCoefficients.twoFactorValue w
        (componentRead (z 0) (V 0)) (componentRead (z 1) (V 1)) := by
  cases w with
  | nil => exact componentWordRead_length_zero z V [] (by simp)
  | cons x w =>
      cases w with
      | nil => exact componentWordRead_length_zero z V [x] (by simp)
      | cons y w =>
          cases w with
          | nil =>
              have h := componentWordRead_ofFn z ![x, y] V
              have hs : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
              rw [Fin.prod_univ_two] at h
              simpa only [List.ofFn_succ, List.ofFn_zero, hs,
                Matrix.cons_val_zero, Matrix.cons_val_one,
                NormalizedKCoefficients.twoFactorValue] using h
          | cons u w =>
              exact componentWordRead_length_zero z V (x :: y :: u :: w) (by simp)

/-- The existing bilinear evaluator is the exact weighted LIST observation. -/
theorem bilinear_wordMoment (P : Expansion RecordVariable) (x y : RecordVariable → ℂ) :
    NormalizedKCoefficients.bilinearEvaluate x y P =
      wordMoment P (fun w => NormalizedKCoefficients.twoFactorValue w x y) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
      rcases t with ⟨c, w⟩
      change c * NormalizedKCoefficients.twoFactorValue w x y +
          NormalizedKCoefficients.bilinearEvaluate x y P =
        c • NormalizedKCoefficients.twoFactorValue w x y +
          wordMoment P (fun w => NormalizedKCoefficients.twoFactorValue w x y)
      rw [ih, smul_eq_mul]

/-- Read the ACTUAL existing full tensor coefficient on two independent
inputs, without diagonal specialization, polarization or factorial factors. -/
theorem orderedCoefficient_binary_component (z : Fin 2 → RecordVariable)
    (n m : ℕ) (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j (orderedCoefficient z n m P V) =
      NormalizedKCoefficients.bilinearEvaluate
        (componentRead (z 0) (V 0)) (componentRead (z 1) (V 1)) (P (i, j)) := by
  rw [orderedCoefficient_component_read, bilinear_wordMoment]
  apply congrArg (wordMoment (P (i, j)))
  funext w
  exact componentWordRead_two z V w

/-- Every other arity is zero for a genuinely two-factor LIST source.
Terms with zero scalar coefficient require no length premise. -/
theorem orderedCoefficient_nonbinary_zero {a : ℕ} (z : Fin a → RecordVariable)
    (n m : ℕ) (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (hP : ∀ k t, t ∈ P k → t.1 ≠ 0 → t.2.length = 2) (ha : a ≠ 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z n m P V = 0 := by
  apply mixedComponent_ext ℂ
  intro i j
  have hz : wordMoment (P (i, j)) (componentWordRead z V) = 0 := by
    unfold wordMoment
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    by_cases hc : t.1 = 0
    · simp only [hc, zero_smul]
    · rw [componentWordRead_length_zero z V t.2 (by rw [hP (i, j) t ht hc]; exact Ne.symm ha)]
      exact smul_zero _
  simpa only [orderedCoefficient_component_read, map_zero] using hz

end ProjectiveTwistorEinsteinGerms.OrderedBinaryTensorCoefficient
end
