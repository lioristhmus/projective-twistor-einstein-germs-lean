module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedLeadingSupportAggregation
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQQuantitativeRankBases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQActualLeadingBudget

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalAllTypePositions OriginalLeadingFamilySpencer
open OriginalLeadingPositionInput OriginalCommonCoordinateSpencer
open OrderedTypeSpliceAccounting OrderedLeadingWeightAccounting
open OrderedLeadingSupportAggregation NormalizedQDegreeWeight
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedSpencerCoefficientRecurrence ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open OrderedSpencerLinear
open scoped BigOperators

theorem normalized_bound_to_mass_bound {d n m : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (C : ℝ) (h : gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ C) :
    gamma r E ≤ C * ((r.factorial : ℝ) / factorialWeight z) := by
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (factorialWeight_pos z)).mpr
    ((div_le_iff₀ (by positivity : 0 < (r.factorial : ℝ))).mp h)

/-- One actual positive leading source obtains its evaluation AND
quantitative mass from the ordinary prior-rank Bounded hypothesis. -/
theorem positive_position_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ d, 0 ≤ A d) (hR : Bounded A (j + 1)) (x : SourceIndex)
    (hz : representativeWord x.1 x.2 ≠ .inl ()) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 5) (j + 1),
      (∀ V, assemble E V = sourceImage z (j + 4) j
        (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)) V x) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        A d * (finalOrderAt z x.2.val : ℝ) ∧ (¬ Active z x → E = 0) := by
  classical
  rcases x with ⟨u, v⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons w ws =>
      let outer := representativeWord (w :: ws)
      let P : Index → Coordinates (j + 5) (j + 1) → Expansion RecordVariable :=
        fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)
      obtain ⟨⟨B, hB, hmass⟩, _⟩ := hR (ws.length + 1) outer
      have hBeval : ∀ ab W, orderedCoefficient outer (j + 5) (j + 1) (P ab) W = assemble B W ab := by
        intro ab W
        convert! (congrFun (hB W) ab).symm using 1
      obtain ⟨E, he, hgamma, hzero⟩ := exists_leading_gamma outer v hz z
        (j + 2) (j + 4) j (Or.inl ⟨by omega, by omega⟩) P B hBeval
      refine ⟨E, he, ?_, ?_⟩
      · by_cases hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z
        · have hd : d = ws.length + 1 := matched_degree outer
            (fun _ : Fin 1 => raiseRecord (outer v)) v z hm
          subst d
          have hraw := normalized_bound_to_mass_bound outer (j + 1) B
            (A (ws.length + 1) * ((j + 1 : ℕ) : ℝ)) hmass
          have hj : j + 2 - 1 = j + 1 := by omega
          have ht := normalized_leading_term_le outer v z hz hm (j + 2) (by omega) B E
            (A (ws.length + 1)) (hA (ws.length + 1)) hgamma
            (by simpa only [hj] using hraw)
          simpa only [finalOrderAt_val] using ht
        · rw [hzero hm, gamma_zero, zero_mul, zero_div]
          exact mul_nonneg (hA d) (Nat.cast_nonneg _)
      · intro hi
        apply hzero
        intro hm
        exact hi ⟨ws.length, outer, v, representativeWord_types (w :: ws), rfl, hz, hm⟩

theorem negative_position_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ d, 0 ≤ A d) (hR : Bounded A (j + 1)) (x : SourceIndex)
    (hz : representativeWord x.1 x.2 ≠ .inl ()) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 1) (j + 5),
      (∀ V, assemble E V = sourceImage z j (j + 4)
        (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))) V x) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        A d * (finalOrderAt z x.2.val : ℝ) ∧ (¬ Active z x → E = 0) := by
  classical
  rcases x with ⟨u, v⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons w ws =>
      let outer := representativeWord (w :: ws)
      let P : Index → Coordinates (j + 1) (j + 5) → Expansion RecordVariable :=
        fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))
      obtain ⟨_, ⟨B, hB, hmass⟩⟩ := hR (ws.length + 1) outer
      have hBeval : ∀ ab W, orderedCoefficient outer (j + 1) (j + 5) (P ab) W = assemble B W ab := by
        intro ab W
        convert! (congrFun (hB W) ab).symm using 1
      obtain ⟨E, he, hgamma, hzero⟩ := exists_leading_gamma outer v hz z
        (j + 2) j (j + 4) (Or.inr ⟨by omega, by omega⟩) P B hBeval
      refine ⟨E, he, ?_, ?_⟩
      · by_cases hm : Matched outer (fun _ : Fin 1 => raiseRecord (outer v)) v z
        · have hd : d = ws.length + 1 := matched_degree outer
            (fun _ : Fin 1 => raiseRecord (outer v)) v z hm
          subst d
          have hraw := normalized_bound_to_mass_bound outer (j + 1) B
            (A (ws.length + 1) * ((j + 1 : ℕ) : ℝ)) hmass
          have hj : j + 2 - 1 = j + 1 := by omega
          have ht := normalized_leading_term_le outer v z hz hm (j + 2) (by omega) B E
            (A (ws.length + 1)) (hA (ws.length + 1)) hgamma
            (by simpa only [hj] using hraw)
          simpa only [finalOrderAt_val] using ht
        · rw [hzero hm, gamma_zero, zero_mul, zero_div]
          exact mul_nonneg (hA d) (Nat.cast_nonneg _)
      · intro hi
        apply hzero
        intro hm
        exact hi ⟨ws.length, outer, v, representativeWord_types (w :: ws), rfl, hz, hm⟩

/-- The ENTIRE actual positive leading source of Q_(j+2),using its
original common support and every original position. The only quantitative
premise is ordinary Bounded A(j+1);no position-evaluation or mass premise. -/
theorem exists_positive_actual_leading {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ d, 0 ≤ A d) (hR : Bounded A (j + 1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 5) (j + 1),
      (∀ V, assemble E V = ∑ u ∈ familyOuterSupport (positiveOuter (j + 1)),
        NormalizedQPositionTensorReassembly.leadingTypeImage z (j + 5) (j + 1)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)) V u) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        A d * ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  apply exists_actual_leading_source_sum z (j + 4) j (j + 2)
    (familyOuterSupport (positiveOuter (j + 1))) _ (A d) (hA d)
  intro x hx
  have hp : x.2 ∈ recordPositions x.1 := (Finset.mem_sigma.mp hx).2
  exact positive_position_bound z A j hA hR x (Finset.mem_filter.mp hp).2

theorem exists_negative_actual_leading {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ d, 0 ≤ A d) (hR : Bounded A (j + 1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 1) (j + 5),
      (∀ V, assemble E V = ∑ u ∈ familyOuterSupport (negativeOuter (j + 1)),
        NormalizedQPositionTensorReassembly.leadingTypeImage z (j + 1) (j + 5)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))) V u) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        A d * ∑ i, (recordOrder (z i) : ℝ) := by
  classical
  apply exists_actual_leading_source_sum z j (j + 4) (j + 2)
    (familyOuterSupport (negativeOuter (j + 1))) _ (A d) (hA d)
  intro x hx
  have hp : x.2 ∈ recordPositions x.1 := (Finset.mem_sigma.mp hx).2
  exact negative_position_bound z A j hA hR x (Finset.mem_filter.mp hp).2

end ProjectiveTwistorEinsteinGerms.NormalizedQActualLeadingBudget
end
