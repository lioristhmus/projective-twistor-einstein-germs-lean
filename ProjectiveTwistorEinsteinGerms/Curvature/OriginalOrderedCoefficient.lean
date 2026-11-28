module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedTensorInputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOrderedCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open scoped BigOperators

/-- Change only the component counts of the SAME record order/chirality.
Coordinates are physical unprimed/primed counts; the negative original
projection row is swapped back. A scalar has its unique zero-spin component. -/
def componentVariable (z : RecordVariable) :
    (Fin (leftValence z + 1) × Fin (rightValence z + 1)) → RecordVariable := by
  rcases z with u | ⟨r, c, k⟩
  · exact fun _ => .inl ()
  · refine Fin.cases ?_ (fun c' => ?_) c
    · exact fun s => .inr ⟨r, ((0 : Fin 2), s)⟩
    · have he : c' = 0 := by
        apply Fin.ext
        have hi := c'.isLt
        omega
      subst c'
      exact fun s => .inr ⟨r, ((1 : Fin 2), (s.2, s.1))⟩

def componentCounts : RecordVariable → ℕ × ℕ
  | .inl _ => (0, 0)
  | .inr ⟨_, c, k⟩ => if c = 0 then (k.1.val, k.2.val) else (k.2.val, k.1.val)

theorem componentCounts_componentVariable (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    componentCounts (componentVariable z s) = (s.1.val, s.2.val) := by
  rcases z with u | ⟨r, c, k⟩
  · have hL : s.1.val = 0 := by
      have h := s.1.isLt
      change s.1.val < 1 at h
      omega
    have hR : s.2.val = 0 := by
      have h := s.2.isLt
      change s.2.val < 1 at h
      omega
    change (0, 0) = (s.1.val, s.2.val)
    rw [hL, hR]
  · fin_cases c <;> rfl

theorem componentVariable_injective (z : RecordVariable) : Function.Injective (componentVariable z) := by
  intro s t h
  have he := congrArg componentCounts h
  rw [componentCounts_componentVariable, componentCounts_componentVariable] at he
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

theorem componentVariable_assignment (U : FreeLists ℂ) (Λ : ℂ) (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recordAssignment U Λ (componentVariable z s) =
      mixedComponent ℂ (leftValence z) (rightValence z) s.1 s.2 (originalInput U Λ z) := by
  rcases z with u | ⟨r, c, k⟩
  · exact (mixedComponent_inverse ℂ 0 0 (fun _ => Λ) s.1 s.2).symm
  · fin_cases c <;> rfl

/-- Ordered component word for a fixed ORIGINAL input-type word.
No input order or repeated occurrence is identified or symmetrized. -/
def componentWord {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) : List RecordVariable :=
  List.ofFn (fun i => componentVariable (z i) (s i))

theorem componentWord_injective {a : ℕ} (z : Fin a → RecordVariable) :
    Function.Injective (componentWord z) := by
  intro s t h
  have he := List.ofFn_injective h
  funext i
  exact componentVariable_injective (z i) (congrFun he i)

/-- Sum only literal repeated copies of this EXACT ordered word. All
original coefficients, multiplicities and signs are included. -/
def wordCoefficient (P : Expansion RecordVariable) (w : List RecordVariable) : ℂ := by
  classical
  exact (P.map (fun t => if t.2 = w then t.1 else 0)).sum

private theorem wordCoefficient_cons (t : ℂ × List RecordVariable)
    (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (t :: P) w = (if t.2 = w then t.1 else 0) + wordCoefficient P w := by
  classical
  rfl

def selectedWords {β : Type*} [Fintype β] (b : β → List RecordVariable)
    (P : Expansion RecordVariable) : Expansion RecordVariable := by
  classical
  exact P.filter (fun t => decide (∃ i, b i = t.2))

private theorem word_sum {β : Type*} [Fintype β]
    (b : β → List RecordVariable) (hb : Function.Injective b)
    (c : ℂ) (w : List RecordVariable) (f : RecordVariable → ℂ) :
    (∑ i, (if w = b i then c else 0) * wordValue f (b i)) =
      if ∃ i, b i = w then c * wordValue f w else 0 := by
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

/-- Exact evaluation of the selected ORIGINAL list equals coefficient
aggregation over an injective finite component family. No factorial
division, sorting of factors, or noncancellation premise is used. -/
theorem grouped_evaluation {β : Type*} [Fintype β]
    (b : β → List RecordVariable) (hb : Function.Injective b)
    (P : Expansion RecordVariable) (f : RecordVariable → ℂ) :
    (∑ i, wordCoefficient P (b i) * wordValue f (b i)) =
      evaluate f (selectedWords b P) := by
  classical
  induction P with
  | nil => simp [wordCoefficient, selectedWords, evaluate]
  | cons t P ih =>
    simp only [wordCoefficient_cons, add_mul, Finset.sum_add_distrib]
    rw [ih, word_sum b hb]
    by_cases h : ∃ i, b i = t.2 <;>
      simp [selectedWords, h, evaluate, smul_eq_mul]

def coordinateProduct {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) :
    MultilinearMap ℂ (fun i => MixedInput ℂ (leftValence (z i)) (rightValence (z i))) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap
    (fun i => mixedComponent ℂ (leftValence (z i)) (rightValence (z i)) (s i).1 (s i).2)

theorem coordinateProduct_original {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1))
    (U : FreeLists ℂ) (Λ : ℂ) :
    coordinateProduct z s (fun i => originalInput U Λ (z i)) =
      wordValue (recordAssignment U Λ) (componentWord z s) := by
  change (∏ i, mixedComponent ℂ (leftValence (z i)) (rightValence (z i))
    (s i).1 (s i).2 (originalInput U Λ (z i))) = _
  rw [componentWord, wordValue_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact (componentVariable_assignment U Λ (z i) (s i)).symm

/-- The original full tensor coefficient for ONE fixed ordered input
type word, obtained by grouping all its original component terms.
This constructs an ambient multilinear map, not a diagram-span witness. -/
def orderedCoefficient {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable) :
    MultilinearMap ℂ (fun i => MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
      (MixedInput ℂ n m) := by
  classical
  exact (mixedRecordLinearEquiv ℂ n m).symm.toLinearMap.compMultilinearMap
    (MultilinearMap.pi (fun k =>
      ∑ s : (∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)),
        wordCoefficient (P k) (componentWord z s) • coordinateProduct z s))

theorem orderedCoefficient_component {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j (orderedCoefficient z n m P V) =
      ∑ s : (∀ h, Fin (leftValence (z h) + 1) × Fin (rightValence (z h) + 1)),
        wordCoefficient (P (i, j)) (componentWord z s) *
          coordinateProduct z s V := by
  classical
  change mixedComponent ℂ n m i j ((mixedRecordLinearEquiv ℂ n m).symm
    (fun k => (∑ s : (∀ h, Fin (leftValence (z h) + 1) × Fin (rightValence (z h) + 1)),
      wordCoefficient (P k) (componentWord z s) • coordinateProduct z s) V)) = _
  rw [mixedComponent_inverse]
  simp only [sum_apply, smul_apply, smul_eq_mul]

theorem orderedCoefficient_original_component {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j
        (orderedCoefficient z n m P (fun h => originalInput U Λ (z h))) =
      evaluate (recordAssignment U Λ) (selectedWords (componentWord z) (P (i, j))) := by
  rw [orderedCoefficient_component]
  simp_rw [coordinateProduct_original]
  exact grouped_evaluation (componentWord z) (componentWord_injective z) (P (i, j)) _

/-- Whole tensor readback of the SAME selected native component lists,
on arbitrary original U and independent Lambda, with no basis rescaling. -/
theorem orderedCoefficient_original {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (U : FreeLists ℂ) (Λ : ℂ) :
    orderedCoefficient z n m P (fun h => originalInput U Λ (z h)) =
      (mixedRecordLinearEquiv ℂ n m).symm (fun k =>
        evaluate (recordAssignment U Λ) (selectedWords (componentWord z) (P k))) := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_original_component, mixedComponent_inverse]

end ProjectiveTwistorEinsteinGerms.OriginalOrderedCoefficient
end
