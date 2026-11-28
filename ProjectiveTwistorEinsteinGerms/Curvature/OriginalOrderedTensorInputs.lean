module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalQValenceBudget
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordExpansion
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOrderedTensorInputs

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion
open scoped BigOperators

/-- The original component functional on one full input. Negative
chirality retains its physical rank order and original count swap. -/
def inputRead (z : RecordVariable) :
    MixedInput ℂ (leftValence z) (rightValence z) →ₗ[ℂ] ℂ := by
  rcases z with u | ⟨r, c, k⟩
  · exact mixedComponent ℂ 0 0 0 0
  · refine Fin.cases ?_ (fun c' => ?_) c
    · exact mixedComponent ℂ (r + 4) r k.1 k.2
    · have he : c' = 0 := by
        apply Fin.ext
        have hi := c'.isLt
        omega
      subst c'
      exact mixedComponent ℂ r (r + 4) k.2 k.1

/-- The SAME actual original free input. The independent cosmological
scalar occupies its original zero-spin one-dimensional tensor input. -/
def originalInput (U : FreeLists ℂ) (Λ : ℂ) (z : RecordVariable) :
    MixedInput ℂ (leftValence z) (rightValence z) := by
  rcases z with u | ⟨r, c, k⟩
  · exact (mixedRecordLinearEquiv ℂ 0 0).symm (fun _ => Λ)
  · refine Fin.cases ?_ (fun c' => ?_) c
    · exact (U r).1
    · have he : c' = 0 := by
        apply Fin.ext
        have hi := c'.isLt
        omega
      subst c'
      exact (U r).2

theorem inputRead_original (U : FreeLists ℂ) (Λ : ℂ) (z : RecordVariable) :
    inputRead z (originalInput U Λ z) = recordAssignment U Λ z := by
  rcases z with u | ⟨r, c, k⟩
  · change mixedComponent ℂ 0 0 0 0
      ((mixedRecordLinearEquiv ℂ 0 0).symm (fun _ => Λ)) = Λ
    exact mixedComponent_inverse ℂ 0 0 _ 0 0
  · fin_cases c <;> rfl

/-- Independent ORIGINAL tensor inputs at every ordered occurrence.
Equal record labels do not identify their occurrence positions. -/
def coefficient {a : ℕ} (z : Fin a → RecordVariable) :
    MultilinearMap ℂ (fun i => MixedInput ℂ (leftValence (z i)) (rightValence (z i))) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap (fun i => inputRead (z i))

theorem coefficient_apply {a : ℕ} (z : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    coefficient z V = ∏ i : Fin a, inputRead (z i) (V i) := rfl

theorem coefficient_original {a : ℕ} (z : Fin a → RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) :
    coefficient z (fun i => originalInput U Λ (z i)) =
      ∏ i : Fin a, recordAssignment U Λ (z i) := by
  rw [coefficient_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact inputRead_original U Λ (z i)

theorem wordValue_ofFn {a : ℕ} (z : Fin a → RecordVariable) (f : RecordVariable → ℂ) :
    wordValue f (List.ofFn z) = ∏ i : Fin a, f (z i) := by
  induction a with
  | zero => simp [wordValue]
  | succ a ih =>
    simp only [List.ofFn_succ, wordValue, Fin.prod_univ_succ, ih]

/-- A literal original uncollected coefficient and its ordered word,
as a complex multilinear coefficient on the original full input spaces. -/
def typedTerm (t : ℂ × List RecordVariable) :
    MultilinearMap ℂ (fun i : Fin t.2.length =>
      MixedInput ℂ (leftValence (t.2.get i)) (rightValence (t.2.get i))) ℂ :=
  t.1 • coefficient (fun i => t.2.get i)

theorem typedTerm_original (t : ℂ × List RecordVariable) (U : FreeLists ℂ) (Λ : ℂ) :
    typedTerm t (fun i => originalInput U Λ (t.2.get i)) =
      t.1 * wordValue (recordAssignment U Λ) t.2 := by
  rw [typedTerm, smul_apply, coefficient_original, smul_eq_mul,
    ← wordValue_ofFn, List.ofFn_get]

/-- Lossless evaluation of ANY native ordered expansion, before collection.
Each summand uses its own actual independent occurrence input spaces. -/
theorem evaluate_typed_terms (P : Expansion RecordVariable) (U : FreeLists ℂ) (Λ : ℂ) :
    evaluate (recordAssignment U Λ) P =
      (P.map (fun t => typedTerm t
        (fun i => originalInput U Λ (t.2.get i)))).sum := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    change t.1 • wordValue (recordAssignment U Λ) t.2 +
      evaluate (recordAssignment U Λ) P = _
    rw [List.map_cons, List.sum_cons, typedTerm_original, ih]
    rfl

/-- Original, unrescaled mixed-component basis vector at the output. -/
def outputBasis (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) : MixedInput ℂ n m :=
  (mixedRecordLinearEquiv ℂ n m).symm (Pi.single k 1)

theorem outputBasis_component (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j (outputBasis n m k) =
      (Pi.single k (1 : ℂ) : (Fin (n + 1) × Fin (m + 1)) → ℂ) (i, j) :=
  mixedComponent_inverse ℂ n m _ i j

/-- The full tensor-valued coefficient associated to a native output
component term, with the literal original output basis and scalar. -/
def outputTerm (t : ℂ × List RecordVariable) (n m : ℕ)
    (k : Fin (n + 1) × Fin (m + 1)) :
    MultilinearMap ℂ (fun i : Fin t.2.length =>
      MixedInput ℂ (leftValence (t.2.get i)) (rightValence (t.2.get i))) (MixedInput ℂ n m) :=
  (typedTerm t).smulRight (outputBasis n m k)

theorem outputTerm_original (t : ℂ × List RecordVariable) (n m : ℕ)
    (k : Fin (n + 1) × Fin (m + 1)) (U : FreeLists ℂ) (Λ : ℂ) :
    outputTerm t n m k (fun i => originalInput U Λ (t.2.get i)) =
      (t.1 * wordValue (recordAssignment U Λ) t.2) • outputBasis n m k := by
  rw [outputTerm, MultilinearMap.smulRight_apply, typedTerm_original]

/- Diagram-span membership and atomic mass are intentionally separate
mathematical obligations; a component basis monomial need not be an atom. -/

end ProjectiveTwistorEinsteinGerms.OriginalOrderedTensorInputs
end
