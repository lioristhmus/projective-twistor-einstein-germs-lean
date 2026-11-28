module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalQThreeSourceDecomposition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNonlinearPositiveRankPositions

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalInnerTypePartition OriginalGeneratorCoefficientSplit
open OriginalAllTypePositions OrderedSpencerRecursion OrderedCandidateWords
open OriginalCommonCoordinateSpencer OriginalGroupedSpencerCoefficient OrderedSpencerLinear
open OriginalLeadingFamilySpencer OriginalQThreeSourceDecomposition
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/-- Original record order is positive. Scalars and order-zero records
cannot supply a nonlinear Q insertion. This is a type test, not a norm. -/
def positiveType : RecordType → Prop
  | .inl _ => False
  | .inr (r, _) => 0 < r

def positiveRecord (z : RecordVariable) : Prop := positiveType (recordType z)

theorem positiveRecord_component (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    positiveRecord (componentVariable z s) ↔ positiveRecord z := by
  simp only [positiveRecord, recordType_componentVariable]

/-- Original scalar source and Q0 are literally empty in every stage. -/
theorem recursive_zero_at_nonpositive (N : ℕ) (cd : Index) (z : RecordVariable)
    (hz : ¬ positiveRecord z) : recursiveGenerator (stage N) cd z = [] := by
  rcases z with u | ⟨r, q⟩
  · cases u
    rfl
  · change ¬ 0 < r at hz
    have hr : r = 0 := by omega
    subst r
    exact recursiveGenerator_zero_rank N cd q

theorem recursive_component_zero (N : ℕ) (cd : Index) (z : RecordVariable)
    (hz : ¬ positiveRecord z)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recursiveGenerator (stage N) cd (componentVariable z s) = [] := by
  apply recursive_zero_at_nonpositive
  intro hs
  exact hz ((positiveRecord_component z s).mp hs)

/-- The SAME native positions, common to all source coordinates. No
position is averaged, relabelled or presumed to have a nonzero coefficient. -/
def nonlinearPositions (u : List RecordType) : Finset (Fin u.length) := by
  classical
  exact Finset.univ.filter (fun i => positiveRecord (representativeWord u i))

theorem nonlinearPositions_card_le (u : List RecordType) :
    (nonlinearPositions u).card ≤ u.length := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (nonlinearPositions u))

/-- The common inner support is empty at every discarded position,
for EVERY source coordinate and component, without a supplied support witness. -/
theorem familyInnerSupport_inactive {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (z : RecordVariable) (hz : ¬ positiveRecord z) :
    familyInnerSupport z (fun j => recursiveGenerator (stage (N j)) (h j)) = ∅ := by
  classical
  have hzero (j : ι) (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
      recursiveGenerator (stage (N j)) (h j) (componentVariable z s) = [] :=
    recursive_component_zero (N j) (h j) z hz s
  ext u
  simp [familyInnerSupport, innerTypeSupport, Finset.mem_biUnion, hzero, typeSupport]

/-- Original lower-Q source through one original finite linear map,
with only positive-record positions retained. The full original inner
support and every ordered multiplicity/sign remain inside each position. -/
def linearRecursiveMoment {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    List RecordType → ℂ
  | [] => 0
  | z :: zs => ∑ i ∈ nonlinearPositions (z :: zs),
      ∑ u ∈ familyInnerSupport (representativeWord (z :: zs) i)
          (fun j => recursiveGenerator (stage (N j)) (h j)),
        L (fun j => wordMoment
          (positionPart (representativeWord (z :: zs)) (representativeWord u) i
            (recursiveGenerator (stage (N j)) (h j)) (P j)) F) k

theorem linear_typed_recursive_positions {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ)
    (v : List RecordType) :
    linearFamilyTypedMoment (fun j => recursiveGenerator (stage (N j)) (h j)) P F L k v =
      linearRecursiveMoment N h P F L k v := by
  classical
  cases v with
  | nil => rfl
  | cons z zs =>
      unfold linearFamilyTypedMoment linearRecursiveMoment
      symm
      apply Finset.sum_subset (Finset.subset_univ (nonlinearPositions (z :: zs)))
      intro i _ hi
      have hz : ¬ positiveRecord (representativeWord (z :: zs) i) := by
        intro hs
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)
      rw [familyInnerSupport_inactive N h _ hz, Finset.sum_empty]

/-- Whole original lower-Q derivative through the SAME source map,
with common outer/inner supports and only genuine positive-rank positions. -/
theorem linear_whole_recursive_positions {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment (derive (recursiveGenerator (stage (N j)) (h j)) (P j)) F) k =
      ∑ v ∈ familyOuterSupport P, linearRecursiveMoment N h P F L k v := by
  rw [linear_whole_family_decomposition]
  apply Finset.sum_congr rfl
  intro v _
  exact linear_typed_recursive_positions N h P F L k v

theorem actual_spencer_recursive_coefficient {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (N : SourceCoordinates n m → ℕ) (h : SourceCoordinates n m → Index)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (MInput n m (JAdjointInput n m (doubleReadout n m
        (fun b c => orderedCoefficient z n m
          (fun l => derive (recursiveGenerator (stage (N (b, c, l))) (h (b, c, l)))
            (P (b, c, l))) V))) ab) =
      ∑ v ∈ familyOuterSupport P, linearRecursiveMoment N h P (componentWordRead z V)
        (spencerLinear n m) (ab, k) v := by
  refine (actual_spencer_coefficient_family z n m
    (fun j => recursiveGenerator (stage (N j)) (h j)) P V ab k).trans ?_
  apply Finset.sum_congr rfl
  intro v _
  exact linear_typed_recursive_positions N h P (componentWordRead z V) (spencerLinear n m) (ab, k) v

/-- ACTUAL original positive Q coefficient: both leading and lower-Q
parts are now finite common-position sums, with scalar and Q0 nonlinear
positions removed. Curvature remains the unchanged original source. -/
theorem original_positive_Q_finite_positions {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 4 + 1) (r + 1)) :
    mixedComponent ℂ (r + 4 + 1) (r + 1) k.1 k.2
      (orderedCoefficient z (r + 4 + 1) (r + 1)
        (fun l => recursiveWord ab (r + 1) ((0 : Fin 2), l)) V) =
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        linearLeadingMoment (fun s => s.2.1) (positiveOuter r) (componentWordRead z V)
          (spencerLinear (r + 4) r) (ab, k) u) +
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        linearRecursiveMoment (fun _ => r) (fun s => s.2.1) (positiveOuter r)
          (componentWordRead z V) (spencerLinear (r + 4) r) (ab, k) u) -
      spencerLinear (r + 4) r (fun s => wordMoment (positiveCurvature r s)
        (componentWordRead z V)) (ab, k) := by
  have he := original_positive_Q_three_parts z r ab V k
  rw [linear_whole_recursive_positions (fun _ : SourceCoordinates (r + 4) r => r)
    (fun s => s.2.1) (positiveOuter r) (componentWordRead z V)
    (spencerLinear (r + 4) r) (ab, k)] at he
  exact he

theorem original_negative_Q_finite_positions {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 1) (r + 4 + 1)) :
    mixedComponent ℂ (r + 1) (r + 4 + 1) k.1 k.2
      (orderedCoefficient z (r + 1) (r + 4 + 1)
        (fun l => recursiveWord ab (r + 1) ((1 : Fin 2), (l.2, l.1))) V) =
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        linearLeadingMoment (fun s => s.2.1) (negativeOuter r) (componentWordRead z V)
          (spencerLinear r (r + 4)) (ab, k) u) +
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        linearRecursiveMoment (fun _ => r) (fun s => s.2.1) (negativeOuter r)
          (componentWordRead z V) (spencerLinear r (r + 4)) (ab, k) u) -
      spencerLinear r (r + 4) (fun s => wordMoment (negativeCurvature r s)
        (componentWordRead z V)) (ab, k) := by
  have he := original_negative_Q_three_parts z r ab V k
  rw [linear_whole_recursive_positions (fun _ : SourceCoordinates r (r + 4) => r)
    (fun s => s.2.1) (negativeOuter r) (componentWordRead z V)
    (spencerLinear r (r + 4)) (ab, k)] at he
  exact he

end ProjectiveTwistorEinsteinGerms.OriginalNonlinearPositiveRankPositions
end
