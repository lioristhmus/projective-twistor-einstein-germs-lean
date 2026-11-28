module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQNonlinearQuantitativePositions
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedNonlinearSupportGrouping

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQActualNonlinearBudget

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalAllTypePositions OriginalCommonCoordinateSpencer
open OriginalNonlinearPositiveRankPositions OrderedSpencerLinear
open OrderedNonlinearSupportGrouping NormalizedQNonlinearQuantitativePositions
open NormalizedQDegreeWeight NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedSpencerCoefficientRecurrence NativeABCInsertionBound
open ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open scoped BigOperators

private theorem record_type_of_positive (x : RecordVariable) (hx : positiveRecord x) :
    ∃ t c, recordType x = .inr (t, c) := by
  rcases x with u | ⟨t, c, q⟩
  · exact False.elim hx
  · exact ⟨t, c, rfl⟩

theorem positive_position_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ i, 0 ≤ A i) (IH : ∀ s < j + 2, Bounded A s) (x : SourceIndex)
    (hx : positiveRecord (representativeWord x.1 x.2.1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 5) (j + 1),
      (∀ V, assemble E V = sourceImage z (j + 2) (j + 1) (j + 4) j
        (fun k => (0, k)) V x) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        (K0 / 4) * A x.1.length * A x.2.2.length ∧ (¬ Active z x → E = 0) := by
  rcases x with ⟨u, v, w⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons y ys =>
      let outer := representativeWord (y :: ys)
      let inner := representativeWord w
      obtain ⟨t, c, ht⟩ := record_type_of_positive (outer v) hx
      obtain ⟨⟨B, hB, hmass⟩, _⟩ := IH (j + 1) (by omega) (ys.length + 1) outer
      let row : Coordinates (outerLeft (j + 2) false + 1) (outerRight (j + 2) false + 1) →
          ProjectionRow (j + 2 - 1) := fun k => (0, k)
      have hB' : ∀ ab W, orderedCoefficient outer (outerLeft (j + 2) false + 1)
          (outerRight (j + 2) false + 1)
          (fun k => NormalizedSpencerCore.recursiveWord ab (j + 2 - 1) (row k)) W =
            assemble B W ab := by
        intro ab W
        convert! (congrFun (hB W) ab).symm using 1
      have hmass' : gamma (j + 2 - 1) B * factorialWeight outer /
          ((j + 2 - 1).factorial : ℝ) ≤ A (ys.length + 1) * ((j + 2 - 1 : ℕ) : ℝ) := by
        convert! hmass using 1
      obtain ⟨E, he, hbound, hzero⟩ := exists_position_from_quantitative_IH outer inner v z A
        (j + 2) t (j + 1) false (by omega) row c ht hA IH B hB' hmass'
      refine ⟨E, ?_, ?_, ?_⟩
      · intro V
        convert! he V using 1
      · convert! hbound using 1
      · intro hi
        apply hzero
        intro V
        convert! (sourceImage_zero_of_inactive z (j + 2) (j + 1) (j + 4) j
          (by omega) (fun k => (0, k)) ⟨y :: ys, v, w⟩ hi V) using 1

theorem negative_position_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ i, 0 ≤ A i) (IH : ∀ s < j + 2, Bounded A s) (x : SourceIndex)
    (hx : positiveRecord (representativeWord x.1 x.2.1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 1) (j + 5),
      (∀ V, assemble E V = sourceImage z (j + 2) (j + 1) j (j + 4)
        (fun k => (1, (k.2, k.1))) V x) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        (K0 / 4) * A x.1.length * A x.2.2.length ∧ (¬ Active z x → E = 0) := by
  rcases x with ⟨u, v, w⟩
  cases u with
  | nil => exact Fin.elim0 v
  | cons y ys =>
      let outer := representativeWord (y :: ys)
      let inner := representativeWord w
      obtain ⟨t, c, ht⟩ := record_type_of_positive (outer v) hx
      obtain ⟨_, ⟨B, hB, hmass⟩⟩ := IH (j + 1) (by omega) (ys.length + 1) outer
      let row : Coordinates (outerLeft (j + 2) true + 1) (outerRight (j + 2) true + 1) →
          ProjectionRow (j + 2 - 1) := fun k => (1, (k.2, k.1))
      have hB' : ∀ ab W, orderedCoefficient outer (outerLeft (j + 2) true + 1)
          (outerRight (j + 2) true + 1)
          (fun k => NormalizedSpencerCore.recursiveWord ab (j + 2 - 1) (row k)) W =
            assemble B W ab := by
        intro ab W
        convert! (congrFun (hB W) ab).symm using 1
      have hmass' : gamma (j + 2 - 1) B * factorialWeight outer /
          ((j + 2 - 1).factorial : ℝ) ≤ A (ys.length + 1) * ((j + 2 - 1 : ℕ) : ℝ) := by
        convert! hmass using 1
      obtain ⟨E, he, hbound, hzero⟩ := exists_position_from_quantitative_IH outer inner v z A
        (j + 2) t (j + 1) true (by omega) row c ht hA IH B hB' hmass'
      refine ⟨E, ?_, ?_, ?_⟩
      · intro V
        convert! he V using 1
      · convert! hbound using 1
      · intro hi
        apply hzero
        intro V
        convert! (sourceImage_zero_of_inactive z (j + 2) (j + 1) j (j + 4)
          (by omega) (fun k => (1, (k.2, k.1))) ⟨y :: ys, v, w⟩ hi V) using 1

/-- The ENTIRE actual nonlinear Q_(j+2) source over all original outer
types,positions and common inner supports. Ordinary rank IH is the only
prior quantitative premise. SAME gamma,all independent inputs,both spins. -/
theorem exists_positive_actual_nonlinear {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ i, 0 ≤ A i) (IH : ∀ s < j + 2, Bounded A s) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 5) (j + 1),
      (∀ V, assemble E V = ∑ u ∈ familyOuterSupport (positiveOuter (j + 1)),
        NormalizedQPositionTensorReassembly.recursiveTypeImage z (j + 1) (j + 5) (j + 1)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)) V u) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        (K0 / 2) * degreeCost A d := by
  classical
  apply exists_actual_nonlinear_source_sum z (j + 2) (j + 1) (j + 4) j
    (familyOuterSupport (positiveOuter (j + 1))) (fun k => (0, k)) A K0 K0_pos.le hA
  intro x hx
  have hp : x.2.1 ∈ nonlinearPositions x.1 := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1
  exact positive_position_bound z A j hA IH x (Finset.mem_filter.mp hp).2

theorem exists_negative_actual_nonlinear {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (j : ℕ) (hA : ∀ i, 0 ≤ A i) (IH : ∀ s < j + 2, Bounded A s) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 1) (j + 5),
      (∀ V, assemble E V = ∑ u ∈ familyOuterSupport (negativeOuter (j + 1)),
        NormalizedQPositionTensorReassembly.recursiveTypeImage z (j + 1) (j + 1) (j + 5)
          (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))) V u) ∧
      gamma (j + 2) E * factorialWeight z / ((j + 2).factorial : ℝ) ≤
        (K0 / 2) * degreeCost A d := by
  classical
  apply exists_actual_nonlinear_source_sum z (j + 2) (j + 1) j (j + 4)
    (familyOuterSupport (negativeOuter (j + 1))) (fun k => (1, (k.2, k.1))) A K0 K0_pos.le hA
  intro x hx
  have hp : x.2.1 ∈ nonlinearPositions x.1 := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1
  exact negative_position_bound z A j hA IH x (Finset.mem_filter.mp hp).2

end ProjectiveTwistorEinsteinGerms.NormalizedQActualNonlinearBudget
end
