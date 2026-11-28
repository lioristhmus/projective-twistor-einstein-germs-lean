module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCore
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpencerPositionRank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQCoefficientRankGates

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient OriginalOrderedTypePartition
open FiniteSpencerPositionRank
open scoped BigOperators

/-- Any nonzero full coefficient on independent full inputs has a genuinely
nonzero aggregated component-word coefficient. No noncancellation premise. -/
theorem ordered_nonzero_word {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : orderedCoefficient z n m P V ≠ 0) :
    ∃ k s, wordCoefficient (P k) (componentWord z s) ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ k s, wordCoefficient (P k) (componentWord z s) = 0 := by
    intro k s
    by_contra hc
    exact hn ⟨k, s, hc⟩
  apply h
  apply mixedComponent_ext ℂ
  intro i j
  rw [orderedCoefficient_component, (mixedComponent ℂ n m i j).map_zero]
  simp only [hz, zero_mul, Finset.sum_const_zero]

private theorem record_of_type (z : RecordVariable) (j : ℕ) (c : Fin 2)
    (h : recordType z = .inr (j, c)) :
    ∃ q : ProjectionRow j, z = .inr ⟨j, q⟩ ∧ q.1 = c := by
  rcases z with u | ⟨k, d, l⟩
  · cases h
  · have he : (k, d) = (j, c) := Sum.inr.inj h
    have hk : k = j := congrArg Prod.fst he
    subst k
    exact ⟨(d, l), rfl, congrArg Prod.snd he⟩

/-- Native rank/arity/valence gates for normalized Q, proved directly from its
accepted literal weight/nonlinearity. No old/new recurrence identification. -/
theorem normalized_word_gates {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (row : ProjectionRow r) (ab : Index)
    (s : ∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1))
    (h : wordCoefficient (NormalizedSpencerCore.recursiveWord ab r row) (componentWord z s) ≠ 0) :
    0 < r ∧ 2 ≤ d ∧
      ((∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
        4 * (∑ i, scalarWeight (z i)) = 2 * r + 6) ∧
      (∀ i j c, recordType (z i) = .inr (j, c) → j < r) := by
  obtain ⟨c, hm, hc⟩ := wordCoefficient_nonzero_term _ _ h
  have hr : 0 < r := by
    by_contra hn
    have he : r = 0 := by omega
    subst r
    rw [NormalizedSpencerCore.recursive_zero] at hm
    cases hm
  have ha : 2 ≤ d := by
    have he := NormalizedSpencerCore.recursive_nonlinear ab r row
      (c, componentWord z s) hm hc
    simpa only [componentWord, List.length_ofFn] using he
  have hv := NormalizedSpencerCore.recursive_valence ab r row (c, componentWord z s) hm hc
  rw [componentWord_input_valence, componentWord_scalar_count] at hv
  refine ⟨hr, ha, hv, ?_⟩
  intro i j e he
  have hx : recordType (componentVariable (z i) (s i)) = .inr (j, e) :=
    (recordType_componentVariable (z i) (s i)).trans he
  obtain ⟨q, hq, _⟩ := record_of_type _ j e hx
  have hz : componentVariable (z i) (s i) ∈ componentWord z s := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [hq] at hz
  exact NormalizedSpencerCore.recursive_strict_lower ab r row (c, componentWord z s) hm hc j q hz

/-- Actual positive full coefficient: EVERY input rank is strictly lower and
its scalar-corrected physical valence is the native one. All full V are allowed. -/
theorem positive_full_gates {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : orderedCoefficient z (r + 4) r
      (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V ≠ 0) :
    0 < r ∧ 2 ≤ d ∧
      ((∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
        4 * (∑ i, scalarWeight (z i)) = 2 * r + 6) ∧
      (∀ i j c, recordType (z i) = .inr (j, c) → j < r) := by
  obtain ⟨k, s, hs⟩ := ordered_nonzero_word z (r + 4) r
    (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V h
  exact normalized_word_gates z r (0, k) ab s hs

theorem negative_full_gates {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : orderedCoefficient z r (r + 4)
      (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V ≠ 0) :
    0 < r ∧ 2 ≤ d ∧
      ((∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
        4 * (∑ i, scalarWeight (z i)) = 2 * r + 6) ∧
      (∀ i j c, recordType (z i) = .inr (j, c) → j < r) := by
  obtain ⟨k, s, hs⟩ := ordered_nonzero_word z r (r + 4)
    (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V h
  exact normalized_word_gates z r (1, (k.2, k.1)) ab s hs

theorem positive_wrong_valence_zero {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (ab : Index)
    (hv : (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
      4 * (∑ i, scalarWeight (z i)) ≠ 2 * r + 6)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z (r + 4) r
      (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V = 0 := by
  by_contra hn
  exact hv (positive_full_gates z r ab V hn).2.2.1

theorem negative_wrong_valence_zero {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (ab : Index)
    (hv : (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
      4 * (∑ i, scalarWeight (z i)) ≠ 2 * r + 6)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z r (r + 4)
      (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V = 0 := by
  by_contra hn
  exact hv (negative_full_gates z r ab V hn).2.2.1

theorem positive_nonlower_record_zero {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index) (i : Fin d) (j : ℕ) (c : Fin 2)
    (ht : recordType (z i) = .inr (j, c)) (hr : r ≤ j)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z (r + 4) r
      (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V = 0 := by
  by_contra hn
  have hlt := (positive_full_gates z r ab V hn).2.2.2 i j c ht
  omega

theorem negative_nonlower_record_zero {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index) (i : Fin d) (j : ℕ) (c : Fin 2)
    (ht : recordType (z i) = .inr (j, c)) (hr : r ≤ j)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z r (r + 4)
      (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V = 0 := by
  by_contra hn
  have hlt := (negative_full_gates z r ab V hn).2.2.2 i j c ht
  omega

theorem positive_low_arity_zero {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index) (hd : d < 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z (r + 4) r
      (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V = 0 := by
  by_contra hn
  have hlen := (positive_full_gates z r ab V hn).2.1
  omega

theorem negative_low_arity_zero {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index) (hd : d < 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z r (r + 4)
      (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V = 0 := by
  by_contra hn
  have hlen := (negative_full_gates z r ab V hn).2.1
  omega

end ProjectiveTwistorEinsteinGerms.NormalizedQCoefficientRankGates
end
