module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPositionListCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalSpecifiedCoefficientComposition
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalWordTensorReadback

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalPositionListCoefficient InlineCoefficientTransport
open scoped BigOperators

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

/-- Reconstruct the ACTUAL original fixed-type position LIST coefficient
on EVERY full input of the original INLINE type word. The exact double
coefficient aggregation is retained; factoring its splice observation into
the actual pulled external/inner product remains a separate bridge. -/
theorem positionPart_coefficient_read {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ h : Fin (a + b), MixedInput ℂ
      (leftValence (wordAt v outer inner h)) (rightValence (wordAt v outer inner h)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j
        (orderedCoefficient (wordAt v outer inner) n m
          (fun k => positionPart outer inner v D (P k)) V) =
      ∑ s : (∀ h, Fin (leftValence (outer h) + 1) × Fin (rightValence (outer h) + 1)),
        ∑ t : (∀ h, Fin (leftValence (inner h) + 1) × Fin (rightValence (inner h) + 1)),
          (wordCoefficient (P (i, j)) (componentWord outer s) *
            wordCoefficient (D (componentVariable (outer v) (s v))) (componentWord inner t)) *
              componentWordRead (wordAt v outer inner) V
                ((componentWord outer s).take v.val ++ componentWord inner t ++
                  (componentWord outer s).drop (v.val + 1)) := by
  rw [orderedCoefficient_component_read]
  simpa only [smul_eq_mul] using wordMoment_positionPart outer inner v D (P (i, j))
    (componentWordRead (wordAt v outer inner) V)

end ProjectiveTwistorEinsteinGerms.OriginalWordTensorReadback
end
