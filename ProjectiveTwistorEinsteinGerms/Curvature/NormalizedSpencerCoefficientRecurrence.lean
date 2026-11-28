module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalNonlinearPositiveRankPositions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedSpencerCoefficientRecurrence

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient OriginalOrderedTypePartition
open OriginalPositionListCoefficient OriginalWordTensorReadback OriginalInnerTypePartition
open OriginalAllTypePositions OriginalGeneratorCoefficientSplit OriginalCommonCoordinateSpencer
open OriginalLeadingFamilySpencer OriginalNonlinearPositiveRankPositions OrderedSpencerLinear
open ActualSpencerAdjoint ActualSpencerComplementaryInverse OriginalUpperRowsTensorBridge
open scoped BigOperators

private theorem moment_append (P Q : Expansion RecordVariable) (F : List RecordVariable → ℂ) :
    wordMoment (P ++ Q) F = wordMoment P F + wordMoment Q F := by
  simp only [wordMoment, List.map_append, List.sum_append]

/-- Same generic generator at the SAME supplied family. This does not identify
the old and normalized stages or their recursive ordered coefficient LISTs. -/
theorem generator_legacy (R : NormalizedSpencerCore.Family) (cd : Index) :
    NormalizedSpencerCore.generator R cd = OrderedSpencerRecursion.generator R cd := rfl

theorem recursive_stage (N t : ℕ) (cd : Index) (q : ProjectionRow t) (ht : t ≤ N) :
    recursiveGenerator (NormalizedSpencerCore.stage N) cd (.inr ⟨t, q⟩) =
      NormalizedSpencerCore.recursiveWord cd t q :=
  NormalizedSpencerCore.stage_diagonal N t cd q ht

theorem recursive_zero_at_nonpositive (N : ℕ) (cd : Index) (z : RecordVariable)
    (hz : ¬ positiveRecord z) :
    recursiveGenerator (NormalizedSpencerCore.stage N) cd z = [] := by
  rcases z with u | ⟨r, q⟩
  · cases u
    rfl
  · change ¬ 0 < r at hz
    have hr : r = 0 := by omega
    subst r
    exact (recursive_stage N 0 cd q (Nat.zero_le N)).trans
      (NormalizedSpencerCore.recursive_zero cd q)

theorem recursive_component_zero (N : ℕ) (cd : Index) (z : RecordVariable)
    (hz : ¬ positiveRecord z)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recursiveGenerator (NormalizedSpencerCore.stage N) cd (componentVariable z s) = [] := by
  apply recursive_zero_at_nonpositive
  intro hs
  exact hz ((positiveRecord_component z s).mp hs)

/-- Scalar and Q0 nonlinear positions have empty common support for ALL
source coordinates and ALL full input components, without a support premise. -/
theorem inner_support_inactive {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (z : RecordVariable) (hz : ¬ positiveRecord z) :
    familyInnerSupport z (fun j => recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j)) = ∅ := by
  classical
  have hzero (j : ι) (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
      recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j) (componentVariable z s) = [] :=
    recursive_component_zero (N j) (h j) z hz s
  ext u
  simp [familyInnerSupport, innerTypeSupport, Finset.mem_biUnion, hzero, typeSupport]

/-- Finite common outer/inner type supports and genuine positive-rank positions.
Each native specified position is summed once; no position is averaged. -/
def recursiveMoment {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    List RecordType → ℂ
  | [] => 0
  | z :: zs => ∑ i ∈ nonlinearPositions (z :: zs),
      ∑ u ∈ familyInnerSupport (representativeWord (z :: zs) i)
          (fun j => recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j)),
        L (fun j => wordMoment
          (positionPart (representativeWord (z :: zs)) (representativeWord u) i
            (recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j)) (P j)) F) k

theorem linear_typed_recursive_positions {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ)
    (v : List RecordType) :
    linearFamilyTypedMoment (fun j => recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j))
      P F L k v = recursiveMoment N h P F L k v := by
  classical
  cases v with
  | nil => rfl
  | cons z zs =>
      unfold linearFamilyTypedMoment recursiveMoment
      symm
      apply Finset.sum_subset (Finset.subset_univ (nonlinearPositions (z :: zs)))
      intro i _ hi
      have hz : ¬ positiveRecord (representativeWord (z :: zs) i) := by
        intro hs
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)
      rw [inner_support_inactive N h _ hz, Finset.sum_empty]

theorem linear_whole_recursive_positions {ι κ : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment
      (derive (recursiveGenerator (NormalizedSpencerCore.stage (N j)) (h j)) (P j)) F) k =
      ∑ v ∈ familyOuterSupport P, recursiveMoment N h P F L k v := by
  rw [linear_whole_family_decomposition]
  apply Finset.sum_congr rfl
  intro v _
  exact linear_typed_recursive_positions N h P F L k v

private theorem coefficient_moment {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (S : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (OrderedSpencerFullCoefficients.outputCoefficient z n m S V ab) =
      spencerLinear n m (fun s => wordMoment (S s) (componentWordRead z V)) (ab, k) := by
  rw [OrderedSpencerFullCoefficients.outputCoefficient_actual]
  exact OriginalQThreeSourceDecomposition.actual_source_moment z n m S V ab k

theorem positive_source_split (r : ℕ) (s : SourceCoordinates (r + 4) r)
    (F : List RecordVariable → ℂ) :
    wordMoment (NormalizedSpencerCore.positiveSource (NormalizedSpencerCore.stage r) r s) F =
      wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s)) F +
      wordMoment (derive (recursiveGenerator (NormalizedSpencerCore.stage r) s.2.1)
        (positiveOuter r s)) F +
      wordMoment (OrderedSpencerFullCoefficients.positiveCurvatureWords r s) F := by
  unfold NormalizedSpencerCore.positiveSource
  rw [positiveOuter_stage, subtract, moment_append, generator_legacy, generator_derive_split]
  rfl

theorem negative_source_split (r : ℕ) (s : SourceCoordinates r (r + 4))
    (F : List RecordVariable → ℂ) :
    wordMoment (NormalizedSpencerCore.negativeSource (NormalizedSpencerCore.stage r) r s) F =
      wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s)) F +
      wordMoment (derive (recursiveGenerator (NormalizedSpencerCore.stage r) s.2.1)
        (negativeOuter r s)) F +
      wordMoment (OrderedSpencerFullCoefficients.negativeCurvatureWords r s) F := by
  unfold NormalizedSpencerCore.negativeSource
  rw [negativeOuter_stage, subtract, moment_append, generator_legacy, generator_derive_split]
  rfl

/-- Complete normalized successor coefficient: common finite leading positions,
positive-rank lower-Q positions, and the ACTUAL signed curvature Spencer WORD
coefficient already carrying the original ABC/mass witness in its own module.
All original positions, signs, scalar inputs and physical ranks are retained. -/
theorem positive_finite_positions {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 4 + 1) (r + 1)) :
    mixedComponent ℂ (r + 4 + 1) (r + 1) k.1 k.2 (positiveCoefficient z (r + 1) V ab) =
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        linearLeadingMoment (fun s => s.2.1) (positiveOuter r) (componentWordRead z V)
          (spencerLinear (r + 4) r) (ab, k) u) +
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        recursiveMoment (fun _ => r) (fun s => s.2.1) (positiveOuter r)
          (componentWordRead z V) (spencerLinear (r + 4) r) (ab, k) u) +
      mixedComponent ℂ (r + 4 + 1) (r + 1) k.1 k.2
        (OrderedSpencerFullCoefficients.outputCoefficient z (r + 4) r
          (OrderedSpencerFullCoefficients.positiveCurvatureWords r) V ab) := by
  rw [positive_successor, coefficient_moment]
  have hs : (fun s => wordMoment
      (NormalizedSpencerCore.positiveSource (NormalizedSpencerCore.stage r) r s) (componentWordRead z V)) =
      (fun s => wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s)) (componentWordRead z V)) +
      (fun s => wordMoment (derive (recursiveGenerator (NormalizedSpencerCore.stage r) s.2.1)
        (positiveOuter r s)) (componentWordRead z V)) +
      (fun s => wordMoment (OrderedSpencerFullCoefficients.positiveCurvatureWords r s) (componentWordRead z V)) :=
    funext (fun s => positive_source_split r s (componentWordRead z V))
  rw [hs, map_add, map_add]
  change (spencerLinear (r + 4) r
    (fun s => wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s)) (componentWordRead z V))
      (ab, k) + _) + _ = _
  rw [linear_whole_leading_family,
    linear_whole_recursive_positions (fun _ : SourceCoordinates (r + 4) r => r)
      (fun s => s.2.1) (positiveOuter r) (componentWordRead z V) (spencerLinear (r + 4) r) (ab, k),
    ← coefficient_moment z (r + 4) r (OrderedSpencerFullCoefficients.positiveCurvatureWords r) V ab k]

theorem negative_finite_positions {d : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 1) (r + 4 + 1)) :
    mixedComponent ℂ (r + 1) (r + 4 + 1) k.1 k.2 (negativeCoefficient z (r + 1) V ab) =
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        linearLeadingMoment (fun s => s.2.1) (negativeOuter r) (componentWordRead z V)
          (spencerLinear r (r + 4)) (ab, k) u) +
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        recursiveMoment (fun _ => r) (fun s => s.2.1) (negativeOuter r)
          (componentWordRead z V) (spencerLinear r (r + 4)) (ab, k) u) +
      mixedComponent ℂ (r + 1) (r + 4 + 1) k.1 k.2
        (OrderedSpencerFullCoefficients.outputCoefficient z r (r + 4)
          (OrderedSpencerFullCoefficients.negativeCurvatureWords r) V ab) := by
  rw [negative_successor, coefficient_moment]
  have hs : (fun s => wordMoment
      (NormalizedSpencerCore.negativeSource (NormalizedSpencerCore.stage r) r s) (componentWordRead z V)) =
      (fun s => wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s)) (componentWordRead z V)) +
      (fun s => wordMoment (derive (recursiveGenerator (NormalizedSpencerCore.stage r) s.2.1)
        (negativeOuter r s)) (componentWordRead z V)) +
      (fun s => wordMoment (OrderedSpencerFullCoefficients.negativeCurvatureWords r s) (componentWordRead z V)) :=
    funext (fun s => negative_source_split r s (componentWordRead z V))
  rw [hs, map_add, map_add]
  change (spencerLinear r (r + 4)
    (fun s => wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s)) (componentWordRead z V))
      (ab, k) + _) + _ = _
  rw [linear_whole_leading_family,
    linear_whole_recursive_positions (fun _ : SourceCoordinates r (r + 4) => r)
      (fun s => s.2.1) (negativeOuter r) (componentWordRead z V) (spencerLinear r (r + 4)) (ab, k),
    ← coefficient_moment z r (r + 4) (OrderedSpencerFullCoefficients.negativeCurvatureWords r) V ab k]

end ProjectiveTwistorEinsteinGerms.NormalizedSpencerCoefficientRecurrence
end
