module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingFamilySpencer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalQThreeSourceDecomposition

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalGroupedSpencerCoefficient OrderedSpencerLinear OrderedSpencerRecursion OrderedCandidateWords
open OriginalGeneratorCoefficientSplit OriginalLeadingFamilySpencer OriginalCommonCoordinateSpencer
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

private theorem moment_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P Q : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (P ++ Q) F = wordMoment P F + wordMoment Q F := by
  simp only [wordMoment, List.map_append, List.sum_append]

private theorem moment_scale {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (c : ℂ) (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (scale c P) F = c • wordMoment P F := by
  induction P with
  | nil => simp only [scale, wordMoment, List.map_nil, List.sum_nil, smul_zero]
  | cons t P ih =>
      change (c * t.1) • F t.2 + wordMoment (scale c P) F =
        c • (t.1 • F t.2 + wordMoment P F)
      rw [ih, smul_add, smul_smul]

private theorem moment_subtract (P Q : Expansion RecordVariable) (F : List RecordVariable → ℂ) :
    wordMoment (subtract P Q) F = wordMoment P F - wordMoment Q F := by
  rw [subtract, moment_append, negate, moment_scale]
  simp only [neg_one_smul, sub_eq_add_neg]

/-- The original actual tensor source coefficient, through precisely
the original M/Jstar/readout, equals its finite coordinate observation. -/
theorem actual_source_moment {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (S : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (MInput n m (JAdjointInput n m (doubleReadout n m
        (fun b c => orderedCoefficient z n m (fun l => S (b, c, l)) V))) ab) =
      spencerLinear n m (fun s => wordMoment (S s) (componentWordRead z V)) (ab, k) := by
  have hs : (fun s => wordMoment (S s) (componentWordRead z V)) =
      (fun s : SourceCoordinates n m => mixedComponent ℂ n m s.2.2.1 s.2.2.2
        (orderedCoefficient z n m (fun l => S (s.1, s.2.1, l)) V)) := by
    funext s
    rw [orderedCoefficient_component_read]
  have he := spencerLinear_actual n m
    (fun b c => orderedCoefficient z n m (fun l => S (b, c, l)) V) ab k
  rw [← hs] at he
  exact he.symm

/-- The SAME original positive rank-r Q LIST, in physical source coordinates. -/
def positiveOuter (r : ℕ) (s : SourceCoordinates (r + 4) r) : RecordWords :=
  recursiveWord s.1 r ((0 : Fin 2), s.2.2)

/-- The native negative count swap, without changing either physical spin factor. -/
def negativeOuter (r : ℕ) (s : SourceCoordinates r (r + 4)) : RecordWords :=
  recursiveWord s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1))

def positiveCurvature (r : ℕ) (s : SourceCoordinates (r + 4) r) : RecordWords :=
  OrderedSpencerSource.KWord s.1 s.2.1 r ((0 : Fin 2), s.2.2)

def negativeCurvature (r : ℕ) (s : SourceCoordinates r (r + 4)) : RecordWords :=
  OrderedSpencerSource.KWord s.1 s.2.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1))

theorem positiveOuter_stage (r : ℕ) (s : SourceCoordinates (r + 4) r) :
    (stage r) s.1 r ((0 : Fin 2), s.2.2) = positiveOuter r s :=
  stage_diagonal r r s.1 ((0 : Fin 2), s.2.2) (Nat.le_refl r)

theorem negativeOuter_stage (r : ℕ) (s : SourceCoordinates r (r + 4)) :
    (stage r) s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)) = negativeOuter r s :=
  stage_diagonal r r s.1 ((1 : Fin 2), (s.2.2.2, s.2.2.1)) (Nat.le_refl r)

theorem positive_source_split (r : ℕ) (s : SourceCoordinates (r + 4) r)
    (F : List RecordVariable → ℂ) :
    wordMoment (positiveSource (stage r) r s) F =
      wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s)) F +
        wordMoment (derive (recursiveGenerator (stage r) s.2.1) (positiveOuter r s)) F -
        wordMoment (positiveCurvature r s) F := by
  unfold positiveSource
  rw [positiveOuter_stage, moment_subtract, generator_derive_split]
  rfl

theorem negative_source_split (r : ℕ) (s : SourceCoordinates r (r + 4))
    (F : List RecordVariable → ℂ) :
    wordMoment (negativeSource (stage r) r s) F =
      wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s)) F +
        wordMoment (derive (recursiveGenerator (stage r) s.2.1) (negativeOuter r s)) F -
        wordMoment (negativeCurvature r s) F := by
  unfold negativeSource
  rw [negativeOuter_stage, moment_subtract, generator_derive_split]
  rfl

/-- The ACTUAL original positive Q_(r+1) full coefficient is exactly
the collapsed leading-position family, plus unchanged lower-Q source,
minus original all-slot curvature. Valid at every rank and independent input. -/
theorem original_positive_Q_three_parts {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 4 + 1) (r + 1)) :
    mixedComponent ℂ (r + 4 + 1) (r + 1) k.1 k.2
      (orderedCoefficient z (r + 4 + 1) (r + 1)
        (fun l => recursiveWord ab (r + 1) ((0 : Fin 2), l)) V) =
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        linearLeadingMoment (fun s => s.2.1) (positiveOuter r) (componentWordRead z V)
          (spencerLinear (r + 4) r) (ab, k) u) +
      spencerLinear (r + 4) r (fun s => wordMoment
        (derive (recursiveGenerator (stage r) s.2.1) (positiveOuter r s))
        (componentWordRead z V)) (ab, k) -
      spencerLinear (r + 4) r (fun s => wordMoment (positiveCurvature r s)
        (componentWordRead z V)) (ab, k) := by
  rw [original_positive_coefficient_recursion, actual_source_moment]
  have hs : (fun s => wordMoment (positiveSource (stage r) r s) (componentWordRead z V)) =
      (fun s => wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s))
        (componentWordRead z V)) +
      (fun s => wordMoment (derive (recursiveGenerator (stage r) s.2.1) (positiveOuter r s))
        (componentWordRead z V)) -
      (fun s => wordMoment (positiveCurvature r s) (componentWordRead z V)) :=
    funext (fun s => positive_source_split r s (componentWordRead z V))
  rw [hs, map_sub, map_add]
  change spencerLinear (r + 4) r
    (fun s => wordMoment (derive (leadingGenerator s.2.1) (positiveOuter r s))
      (componentWordRead z V)) (ab, k) + _ - _ = _
  rw [linear_whole_leading_family]

/-- The SAME complete coefficient identity for original negative Q,
retaining the native count swap, source order and independent scalar Lambda. -/
theorem original_negative_Q_three_parts {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (k : Coordinates (r + 1) (r + 4 + 1)) :
    mixedComponent ℂ (r + 1) (r + 4 + 1) k.1 k.2
      (orderedCoefficient z (r + 1) (r + 4 + 1)
        (fun l => recursiveWord ab (r + 1) ((1 : Fin 2), (l.2, l.1))) V) =
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        linearLeadingMoment (fun s => s.2.1) (negativeOuter r) (componentWordRead z V)
          (spencerLinear r (r + 4)) (ab, k) u) +
      spencerLinear r (r + 4) (fun s => wordMoment
        (derive (recursiveGenerator (stage r) s.2.1) (negativeOuter r s))
        (componentWordRead z V)) (ab, k) -
      spencerLinear r (r + 4) (fun s => wordMoment (negativeCurvature r s)
        (componentWordRead z V)) (ab, k) := by
  rw [original_negative_coefficient_recursion, actual_source_moment]
  have hs : (fun s => wordMoment (negativeSource (stage r) r s) (componentWordRead z V)) =
      (fun s => wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s))
        (componentWordRead z V)) +
      (fun s => wordMoment (derive (recursiveGenerator (stage r) s.2.1) (negativeOuter r s))
        (componentWordRead z V)) -
      (fun s => wordMoment (negativeCurvature r s) (componentWordRead z V)) :=
    funext (fun s => negative_source_split r s (componentWordRead z V))
  rw [hs, map_sub, map_add]
  change spencerLinear r (r + 4)
    (fun s => wordMoment (derive (leadingGenerator s.2.1) (negativeOuter r s))
      (componentWordRead z V)) (ab, k) + _ - _ = _
  rw [linear_whole_leading_family]

/-- The original rank-one step has NO leading or lower-Q source:
outer Q0 is literally the empty LIST, before any coefficient observation. -/
theorem positive_source_zero_rank (s : SourceCoordinates 4 0) :
    positiveSource (stage 0) 0 s = negate (positiveCurvature 0 s) := by
  unfold positiveSource
  rw [stage_diagonal 0 0 s.1 ((0 : Fin 2), s.2.2) (Nat.le_refl 0), recursive_zero]
  rfl

theorem negative_source_zero_rank (s : SourceCoordinates 0 4) :
    negativeSource (stage 0) 0 s = negate (negativeCurvature 0 s) := by
  unfold negativeSource
  rw [stage_diagonal 0 0 s.1 ((1 : Fin 2), (s.2.2.2, s.2.2.1)) (Nat.le_refl 0), recursive_zero]
  rfl

end ProjectiveTwistorEinsteinGerms.OriginalQThreeSourceDecomposition
end
