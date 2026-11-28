module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerFiniteCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPositionListCoefficientCore

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpencerPositionRank

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OrderedCandidateWeight OrderedSpencerFiniteCore
open scoped BigOperators

def recursiveGenerator (R : Family) (cd : Index) : RecordVariable → Expansion RecordVariable
  | .inl _ => []
  | .inr ⟨r, q⟩ => R cd r q

theorem recursiveGenerator_stage (N t : ℕ) (cd : Index) (q : ProjectionRow t) (ht : t ≤ N) :
    recursiveGenerator (stage N) cd (.inr ⟨t, q⟩) = recursiveWord cd t q :=
  stage_diagonal N t cd q ht

theorem recursiveGenerator_zero_rank (N : ℕ) (cd : Index) (q : ProjectionRow 0) :
    recursiveGenerator (stage N) cd (.inr ⟨0, q⟩) = [] :=
  (recursiveGenerator_stage N 0 cd q (Nat.zero_le N)).trans (recursive_zero cd q)

private def positiveRecord (z : RecordVariable) : Prop :=
  match recordType z with
  | .inl _ => False
  | .inr (r, _) => 0 < r

private theorem positiveRecord_component (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    positiveRecord (componentVariable z s) ↔ positiveRecord z := by
  simp only [positiveRecord, recordType_componentVariable]

private theorem recursive_component_zero (N : ℕ) (cd : Index) (z : RecordVariable)
    (hz : ¬ positiveRecord z)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recursiveGenerator (stage N) cd (componentVariable z s) = [] := by
  have hn : ¬ positiveRecord (componentVariable z s) := by
    intro hp
    exact hz ((positiveRecord_component z s).mp hp)
  generalize componentVariable z s = x at hn ⊢
  rcases x with u | ⟨t, q⟩
  · cases u
    rfl
  · change ¬ 0 < t at hn
    have ht : t = 0 := by omega
    subst t
    exact recursiveGenerator_zero_rank N cd q

private theorem valences_componentVariable (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    (leftValence (componentVariable z s), rightValence (componentVariable z s)) =
      (leftValence z, rightValence z) := by
  rcases z with u | ⟨r, c, k⟩
  · cases u
    rfl
  · fin_cases c <;> rfl

theorem recursive_positive_order (ab : Index) (r : ℕ) (q : ProjectionRow r)
    (e : ℂ × List RecordVariable) (he : e ∈ recursiveWord ab r q) : 1 ≤ r := by
  by_contra hn
  have hr : r = 0 := by omega
  subst r
  rw [recursive_zero] at he
  cases he

theorem wordCoefficient_nonzero_term (P : Expansion RecordVariable) (w : List RecordVariable)
    (h : wordCoefficient P w ≠ 0) : ∃ c : ℂ, (c, w) ∈ P ∧ c ≠ 0 := by
  classical
  revert h
  induction P with
  | nil => intro h; simp [wordCoefficient] at h
  | cons t P ih =>
    intro h
    change (if t.2 = w then t.1 else 0) + wordCoefficient P w ≠ 0 at h
    by_cases ht : t.2 = w
    · by_cases hc : t.1 = 0
      · rw [ite_eq_left ht, hc, zero_add] at h
        obtain ⟨c, hm, hn⟩ := ih h
        exact ⟨c, List.mem_cons_of_mem t hm, hn⟩
      · exact ⟨t.1, List.mem_cons.mpr (Or.inl (Prod.ext rfl ht.symm)), hc⟩
    · rw [ite_eq_right ht, zero_add] at h
      obtain ⟨c, hm, hn⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem t hm, hn⟩

private theorem wordSpinValence_ofFn {a : ℕ} (z : Fin a → RecordVariable) :
    wordSpinValence (List.ofFn z) =
      (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) := by
  induction a with
  | zero => simp [wordSpinValence]
  | succ a ih =>
    rw [List.ofFn_succ, wordSpinValence, ih]
    simp only [Fin.sum_univ_succ]
    omega

private theorem wordScalarCount_ofFn {a : ℕ} (z : Fin a → RecordVariable) :
    wordScalarCount (List.ofFn z) = ∑ i, scalarWeight (z i) := by
  induction a with
  | zero => simp [wordScalarCount]
  | succ a ih => simp only [List.ofFn_succ, wordScalarCount, ih, Fin.sum_univ_succ]

private theorem scalarWeight_componentVariable (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    scalarWeight (componentVariable z s) = scalarWeight z := by
  rcases z with u | ⟨r, c, k⟩
  · cases u
    rfl
  · fin_cases c <;> rfl

theorem componentWord_input_valence {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) :
    wordSpinValence (componentWord z s) =
      (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) := by
  rw [componentWord, wordSpinValence_ofFn]
  apply congrArg₂ (fun x y : ℕ => x + y)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg Prod.fst (valences_componentVariable (z i) (s i))
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg Prod.snd (valences_componentVariable (z i) (s i))

theorem componentWord_scalar_count {a : ℕ} (z : Fin a → RecordVariable)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)) :
    wordScalarCount (componentWord z s) = ∑ i, scalarWeight (z i) := by
  rw [componentWord, wordScalarCount_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  exact scalarWeight_componentVariable (z i) (s i)

/-- Nonzero ACTUAL position observation yields a nonzero aggregated
outer/inner coefficient pair. Cancellations and duplicate terms remain allowed. -/
theorem position_nonzero_word_pair {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable)
    (P : Expansion RecordVariable) (F : List RecordVariable → M)
    (h : wordMoment (positionPart outer inner v D P) F ≠ 0) :
    ∃ s t, wordCoefficient P (componentWord outer s) ≠ 0 ∧
      wordCoefficient (D (componentVariable (outer v) (s v))) (componentWord inner t) ≠ 0 := by
  classical
  by_contra hn
  apply h
  rw [wordMoment_positionPart]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  by_cases ho : wordCoefficient P (componentWord outer s) = 0
  · simp only [ho, zero_mul, zero_smul]
  · have hi : wordCoefficient (D (componentVariable (outer v) (s v)))
        (componentWord inner t) = 0 := by
      by_contra hi
      exact hn ⟨s, t, ho, hi⟩
    simp only [hi, mul_zero, zero_smul]

private theorem record_of_type (z : RecordVariable) (j : ℕ) (c : Fin 2)
    (h : recordType z = .inr (j, c)) :
    ∃ q : ProjectionRow j, z = .inr ⟨j, q⟩ ∧ q.1 = c := by
  rcases z with u | ⟨k, d, l⟩
  · cases h
  · have he : (k, d) = (j, c) := Sum.inr.inj h
    have hk : k = j := congrArg Prod.fst he
    subst k
    exact ⟨(d, l), rfl, congrArg Prod.snd he⟩

/-- Native gates from an aggregated original word coefficient, with
the supporting nonzero literal term DERIVED rather than assumed. -/
theorem recursive_word_gates {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (q : ProjectionRow r) (ab : Index)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1))
    (h : wordCoefficient (recursiveWord ab r q) (componentWord z s) ≠ 0) :
    0 < r ∧
      ((∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
        4 * (∑ i, scalarWeight (z i)) = 2 * r + 6) ∧
      (∀ i j c, recordType (z i) = .inr (j, c) → j < r) := by
  obtain ⟨c, hm, hc⟩ := wordCoefficient_nonzero_term _ _ h
  have hr := recursive_positive_order ab r q (c, componentWord z s) hm
  have hv := recursive_valence ab r q (c, componentWord z s) hm hc
  rw [componentWord_input_valence, componentWord_scalar_count] at hv
  refine ⟨by omega, hv, ?_⟩
  intro i j d hd
  have hx : recordType (componentVariable (z i) (s i)) = .inr (j, d) :=
    (recordType_componentVariable (z i) (s i)).trans hd
  obtain ⟨row, he, _⟩ := record_of_type _ j d hx
  have hz : componentVariable (z i) (s i) ∈ componentWord z s :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [he] at hz
  exact recursive_strict_lower ab r q (c, componentWord z s) hm hc j row hz

private theorem positive_record_exists (z : RecordVariable) (h : positiveRecord z) :
    ∃ (t : ℕ) (q : ProjectionRow t), 0 < t ∧ z = .inr ⟨t, q⟩ := by
  rcases z with u | ⟨t, q⟩
  · cases u
    exact h.elim
  · exact ⟨t, q, h, rfl⟩

/-- Actual nonzero nonlinear position, on an arbitrary full observation:
selected rank is positive and STRICTLY below the original outer Q rank.
The original stage input becomes the same original Q_t, with exact inner
valence and all inner records strictly lower. No input is replaced. -/
theorem recursive_position_gates {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (R N : ℕ) (hN : R ≤ N) (row : ProjectionRow R) (ab cd : Index)
    (F : List RecordVariable → M)
    (h : wordMoment (positionPart outer inner v (recursiveGenerator (stage N) cd)
      (recursiveWord ab R row)) F ≠ 0) :
    ∃ (t : ℕ) (q : ProjectionRow t), 0 < t ∧ t < R ∧
      recordType (outer v) = .inr (t, q.1) ∧
      ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) +
        4 * (∑ i, scalarWeight (outer i)) = 2 * R + 6) ∧
      ((∑ i, leftValence (inner i)) + (∑ i, rightValence (inner i)) +
        4 * (∑ i, scalarWeight (inner i)) = 2 * t + 6) ∧
      (∀ i j c, recordType (inner i) = .inr (j, c) → j < t) := by
  classical
  obtain ⟨s, u, ho, hi⟩ := position_nonzero_word_pair outer inner v _ _ F h
  have hg := recursive_word_gates outer R row ab s ho
  have hp : positiveRecord (outer v) := by
    by_contra hn
    rw [recursive_component_zero N cd (outer v) hn (s v)] at hi
    exact hi rfl
  obtain ⟨t, q, ht, hv⟩ := positive_record_exists (outer v) hp
  have htype : recordType (outer v) = .inr (t, q.1) := by rw [hv]; rfl
  have hlow := hg.2.2 v t q.1 htype
  have hc : recordType (componentVariable (outer v) (s v)) = .inr (t, q.1) :=
    (recordType_componentVariable (outer v) (s v)).trans htype
  obtain ⟨q', he, hq'⟩ := record_of_type _ t q.1 hc
  rw [he, recursiveGenerator_stage N t cd q' (by omega)] at hi
  have hin := recursive_word_gates inner t q' cd u hi
  refine ⟨t, q', ht, hlow, ?_, hg.2.1, hin.2.1, hin.2.2⟩
  rw [hq']
  exact htype

/-- The paper's 0<t<=r-2 and outer valence bound follow from the
NONZERO positional contribution itself, without separately assuming
nonzero outer and inner coefficient evaluations. -/
theorem paper_position_rank_gates {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (r N : ℕ) (hN : r - 1 ≤ N)
    (row : ProjectionRow (r - 1)) (ab cd : Index) (F : List RecordVariable → M)
    (h : wordMoment (positionPart outer inner v (recursiveGenerator (stage N) cd)
      (recursiveWord ab (r - 1) row)) F ≠ 0) :
    ∃ (t : ℕ) (q : ProjectionRow t), (0 < t ∧ t ≤ r - 2) ∧
      recordType (outer v) = .inr (t, q.1) ∧
      ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤ 2 * r + 4) ∧
      ((∑ i, leftValence (inner i)) + (∑ i, rightValence (inner i)) +
        4 * (∑ i, scalarWeight (inner i)) = 2 * t + 6) ∧
      (∀ i j c, recordType (inner i) = .inr (j, c) → j < t) := by
  obtain ⟨t, q, ht, htr, hty, hout, hin, hlow⟩ :=
    recursive_position_gates outer inner v (r - 1) N hN row ab cd F h
  refine ⟨t, q, ⟨ht, by omega⟩, hty, ?_, hin, hlow⟩
  omega

theorem linear_nonzero_coordinate {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (L : (ι → ℂ) →ₗ[ℂ] M) (f : ι → ℂ) (h : L f ≠ 0) : ∃ i, f i ≠ 0 := by
  classical
  by_contra hn
  have hf : f = 0 := by
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  exact h (hf ▸ L.map_zero)

/-- This includes the ACTUAL finite Spencer linear map: a nonzero
image has a genuine contributing coordinate, and its native insertion
rank/valence gates are derived with all cancellations retained. -/
theorem linear_position_rank_gates {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (r : ℕ) (N : ι → ℕ) (hN : ∀ i, r - 1 ≤ N i)
    (row : ι → ProjectionRow (r - 1)) (ab cd : ι → Index)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] M)
    (h : L (fun i => wordMoment
      (positionPart outer inner v (recursiveGenerator (stage (N i)) (cd i))
        (recursiveWord (ab i) (r - 1) (row i))) F) ≠ 0) :
    ∃ (t : ℕ) (q : ProjectionRow t), (0 < t ∧ t ≤ r - 2) ∧
      recordType (outer v) = .inr (t, q.1) ∧
      ((∑ i, leftValence (outer i)) + (∑ i, rightValence (outer i)) ≤ 2 * r + 4) ∧
      ((∑ i, leftValence (inner i)) + (∑ i, rightValence (inner i)) +
        4 * (∑ i, scalarWeight (inner i)) = 2 * t + 6) ∧
      (∀ i j c, recordType (inner i) = .inr (j, c) → j < t) := by
  obtain ⟨i, hi⟩ := linear_nonzero_coordinate L _ h
  exact paper_position_rank_gates outer inner v r (N i) (hN i) (row i)
    (ab i) (cd i) F hi

end ProjectiveTwistorEinsteinGerms.FiniteSpencerPositionRank
end
