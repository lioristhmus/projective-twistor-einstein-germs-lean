module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedTypePartition
public import Mathlib.Data.List.GetD

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPositionListCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition
open scoped BigOperators

/-- A linear observation of the original weighted word LIST. This is
not a norm or mass; literal duplicates and signs are summed exactly. -/
def wordMoment {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P : Expansion RecordVariable) (F : List RecordVariable → M) : M :=
  (P.map (fun t => t.1 • F t.2)).sum

private theorem wordMoment_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P Q : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (P ++ Q) F = wordMoment P F + wordMoment Q F := by
  simp only [wordMoment, List.map_append, List.sum_append]

private theorem coefficient_cons (t : ℂ × List RecordVariable)
    (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (t :: P) w = (if t.2 = w then t.1 else 0) + wordCoefficient P w := by
  classical
  rfl

private theorem single_word_sum {β M : Type*} [Fintype β]
    [AddCommMonoid M] [Module ℂ M]
    (b : β → List RecordVariable) (hb : Function.Injective b)
    (c : ℂ) (w : List RecordVariable) (F : List RecordVariable → M) :
    (∑ i, (if w = b i then c else 0) • F (b i)) =
      if ∃ i, b i = w then c • F w else 0 := by
  classical
  by_cases h : ∃ i, b i = w
  · obtain ⟨j, hj⟩ := h
    have hs (i : β) : (w = b i) ↔ i = j := by
      constructor
      · intro he
        exact (hb (hj.trans he)).symm
      · intro he
        subst i
        exact hj.symm
    rw [ite_eq_left ⟨j, hj⟩]
    simp [hs, hj]
  · have hn (i : β) : w ≠ b i := fun he => h ⟨i, he.symm⟩
    simp [h, hn]

/-- Exact grouping for arbitrary vector-valued linear word observations.
No multiplicative evaluation or diagonal-input restriction is imposed. -/
theorem wordMoment_selected {β M : Type*} [Fintype β]
    [AddCommMonoid M] [Module ℂ M]
    (b : β → List RecordVariable) (hb : Function.Injective b)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (selectedWords b P) F = ∑ i, wordCoefficient P (b i) • F (b i) := by
  classical
  symm
  induction P with
  | nil => simp [wordCoefficient, selectedWords, wordMoment]
  | cons t P ih =>
    simp only [coefficient_cons, add_smul, Finset.sum_add_distrib]
    rw [ih, single_word_sum b hb]
    by_cases h : ∃ i, b i = t.2 <;>
      simp [selectedWords, h, wordMoment]

private theorem wordMoment_flatMap {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (L : List α) (G : α → Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (L.flatMap G) F = (L.map (fun x => wordMoment (G x) F)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, wordMoment_append, List.map_cons, List.sum_cons, ih]

private theorem wordMoment_scaled_map {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P : Expansion RecordVariable) (c : ℂ) (g : List RecordVariable → List RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (P.map (fun t => (c * t.1, g t.2))) F =
      c • wordMoment P (fun w => F (g w)) := by
  induction P with
  | nil => simp [wordMoment]
  | cons t P ih =>
    change (c * t.1) • F (g t.2) + wordMoment (P.map (fun t => (c * t.1, g t.2))) F =
      c • (t.1 • F (g t.2) + wordMoment P (fun w => F (g w)))
    rw [ih, smul_add, smul_smul]

theorem componentWord_getD {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
    (v : Fin (a + 1)) :
    (componentWord outer s).getD v.val (outer v) = componentVariable (outer v) (s v) := by
  have hv : v.val < (componentWord outer s).length := by
    simpa only [componentWord, List.length_ofFn] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  simp only [componentWord, List.getElem_ofFn]

/-- Every selected ORIGINAL outer word has this actual native position.
The default-valued lookup used below never supplies a replacement label. -/
theorem selected_position_in_bounds {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (P : Expansion RecordVariable) (t : ℂ × List RecordVariable)
    (ht : t ∈ selectedWords (componentWord outer) P) : v.val < t.2.length := by
  classical
  have hs : ∃ s, componentWord outer s = t.2 := by
    have hfilter := (List.mem_filter.mp ht).2
    simpa only [decide_eq_true_eq] using hfilter
  obtain ⟨s, hs⟩ := hs
  rw [← hs, componentWord, List.length_ofFn]
  exact v.isLt

theorem selected_position_get {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (P : Expansion RecordVariable) (t : ℂ × List RecordVariable)
    (ht : t ∈ selectedWords (componentWord outer) P) :
    t.2.getD v.val (outer v) =
      t.2.get ⟨v.val, selected_position_in_bounds outer v P t ht⟩ :=
  List.getD_eq_get t.2 (outer v) ⟨v.val, selected_position_in_bounds outer v P t ht⟩

/-- Literal fixed-position piece of the ORIGINAL positional LIST,
filtered only by one outer and one inner type fibre. Coefficient product,
outer/inner term order, duplicates, zeros and prefix/inner/suffix remain. -/
def positionPart {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1))
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable) :
    Expansion RecordVariable :=
  (selectedWords (componentWord outer) P).flatMap (fun t =>
    (selectedWords (componentWord inner) (D (t.2.getD v.val (outer v)))).map (fun u =>
      (t.1 * u.1, t.2.take v.val ++ u.2 ++ t.2.drop (v.val + 1))))

/-- Exact coupled double coefficient aggregation of the SAME original
fixed-position LIST, for arbitrary vector-valued linear observations. -/
theorem wordMoment_positionPart {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (positionPart outer inner v D P) F =
      ∑ s : (∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)),
        ∑ t : (∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)),
          (wordCoefficient P (componentWord outer s) *
            wordCoefficient (D (componentVariable (outer v) (s v))) (componentWord inner t)) •
              F ((componentWord outer s).take v.val ++ componentWord inner t ++
                (componentWord outer s).drop (v.val + 1)) := by
  classical
  have hmap (t : ℂ × List RecordVariable) :
      wordMoment
        ((selectedWords (componentWord inner) (D (t.2.getD v.val (outer v)))).map
          (fun u => (t.1 * u.1, t.2.take v.val ++ u.2 ++ t.2.drop (v.val + 1)))) F =
        t.1 • wordMoment
          (selectedWords (componentWord inner) (D (t.2.getD v.val (outer v))))
          (fun u => F (t.2.take v.val ++ u ++ t.2.drop (v.val + 1))) :=
    wordMoment_scaled_map _ t.1
      (fun u => t.2.take v.val ++ u ++ t.2.drop (v.val + 1)) F
  rw [positionPart, wordMoment_flatMap]
  simp_rw [hmap]
  change wordMoment (selectedWords (componentWord outer) P)
    (fun w => wordMoment
      (selectedWords (componentWord inner) (D (w.getD v.val (outer v))))
      (fun u => F (w.take v.val ++ u ++ w.drop (v.val + 1)))) = _
  rw [wordMoment_selected _ (componentWord_injective outer)]
  simp_rw [wordMoment_selected _ (componentWord_injective inner), componentWord_getD,
    Finset.smul_sum, smul_smul]

theorem wordMoment_indicator (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordMoment P (fun u => if u = w then (1 : ℂ) else 0) = wordCoefficient P w := by
  classical
  induction P with
  | nil => rfl
  | cons t P ih =>
    change t.1 • (if t.2 = w then (1 : ℂ) else 0) +
        wordMoment P (fun u => if u = w then (1 : ℂ) else 0) =
      (if t.2 = w then t.1 else 0) + wordCoefficient P w
    rw [ih]
    split_ifs <;> simp

/-- Every literal ordered word coefficient of the ORIGINAL piece,
including all repeated/opposite terms, is the exact coupled double sum. -/
theorem wordCoefficient_positionPart {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable)
    (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (positionPart outer inner v D P) w =
      ∑ s : (∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)),
        ∑ t : (∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)),
          (wordCoefficient P (componentWord outer s) *
            wordCoefficient (D (componentVariable (outer v) (s v))) (componentWord inner t)) *
              (if (componentWord outer s).take v.val ++ componentWord inner t ++
                (componentWord outer s).drop (v.val + 1) = w then 1 else 0) := by
  classical
  simpa only [wordMoment_indicator, smul_eq_mul] using
    wordMoment_positionPart outer inner v D P (fun u => if u = w then (1 : ℂ) else 0)

end ProjectiveTwistorEinsteinGerms.OriginalPositionListCoefficient
end
