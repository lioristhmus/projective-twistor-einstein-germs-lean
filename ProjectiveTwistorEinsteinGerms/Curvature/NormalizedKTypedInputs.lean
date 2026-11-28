module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKFullCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKTypedInputs

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedCoefficient OriginalOrderedTypePartition
open OrderedBinaryTensorCoefficient NormalizedKMixedInputs

abbrev positiveVariable (r : ℕ) : RecordVariable := .inr ⟨r, (0, (0, 0))⟩
abbrev negativeVariable (r : ℕ) : RecordVariable := .inr ⟨r, (1, (0, 0))⟩

/-- Two independently supplied full tensor occurrences, with their original types. -/
def binaryInputs (x y : RecordVariable)
    (X : MixedInput ℂ (leftValence x) (rightValence x))
    (Y : MixedInput ℂ (leftValence y) (rightValence y)) :
    ∀ i : Fin 2, MixedInput ℂ (leftValence (![x, y] i)) (rightValence (![x, y] i)) :=
  Fin.cases X (Fin.cases Y (fun i => Fin.elim0 i))

private theorem componentRead_ne_type (z : RecordVariable)
    (V : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable)
    (h : recordType x ≠ recordType z) : componentRead z V x = 0 := by
  classical
  unfold componentRead
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro he
  apply h
  rw [he, recordType_componentVariable]

/-- Exact positive full-input component read, with all other types zero. -/
theorem positive_componentRead (r : ℕ) (T : FreePlus ℂ r) :
    componentRead (positiveVariable r) T = targetCoordinates r (T, 0) := by
  funext x
  rcases x with u | ⟨j, c, k⟩
  · cases u
    rw [componentRead_ne_type (positiveVariable r) T (.inl ())
      (by simp [recordType])]
    rfl
  · by_cases hj : j = r
    · subst j
      fin_cases c
      · have he := componentRead_componentVariable (positiveVariable r) T k
        change componentRead (positiveVariable r) T (.inr ⟨r, (0, k)⟩) =
          mixedComponent ℂ (r + 4) r k.1 k.2 T at he
        simpa [targetCoordinates, targetValue, rowLinear] using he
      · exact (componentRead_ne_type (positiveVariable r) T (.inr ⟨r, (1, k)⟩)
          (by simp [recordType])).trans (by simp [targetCoordinates, targetValue, rowLinear])
    · have hn : recordType (.inr ⟨j, (c, k)⟩) ≠ recordType (positiveVariable r) := by
        intro he
        apply hj
        exact congrArg Prod.fst (Sum.inr.inj he)
      rw [componentRead_ne_type (positiveVariable r) T (.inr ⟨j, (c, k)⟩) hn]
      simp [targetCoordinates, targetValue, hj]

/-- Exact negative full-input read, retaining the physical component-count swap. -/
theorem negative_componentRead (r : ℕ) (T : FreeMinus ℂ r) :
    componentRead (negativeVariable r) T = targetCoordinates r (0, T) := by
  funext x
  rcases x with u | ⟨j, c, k⟩
  · cases u
    rw [componentRead_ne_type (negativeVariable r) T (.inl ())
      (by simp [recordType])]
    rfl
  · by_cases hj : j = r
    · subst j
      fin_cases c
      · exact (componentRead_ne_type (negativeVariable r) T (.inr ⟨r, (0, k)⟩)
          (by simp [recordType])).trans (by simp [targetCoordinates, targetValue, rowLinear])
      · have he := componentRead_componentVariable (negativeVariable r) T (k.2, k.1)
        change componentRead (negativeVariable r) T (.inr ⟨r, (1, k)⟩) =
          mixedComponent ℂ r (r + 4) k.2 k.1 T at he
        simpa [targetCoordinates, targetValue, rowLinear] using he
    · have hn : recordType (.inr ⟨j, (c, k)⟩) ≠ recordType (negativeVariable r) := by
        intro he
        apply hj
        exact congrArg Prod.fst (Sum.inr.inj he)
      rw [componentRead_ne_type (negativeVariable r) T (.inr ⟨j, (c, k)⟩) hn]
      simp [targetCoordinates, targetValue, hj]

theorem curvature_zero_coordinates (W : TargetInput 0) :
    targetCoordinates 0 W = curvatureCoordinates (W, 0) := by
  funext x
  rcases x with u | ⟨j, q⟩
  · rfl
  · cases j <;> simp [targetCoordinates, targetValue, curvatureCoordinates, curvatureValue]

theorem positive_curvature_read (T : FreePlus ℂ 0) :
    componentRead (positiveVariable 0) T = curvatureCoordinates ((T, 0), 0) := by
  rw [positive_componentRead, curvature_zero_coordinates]

theorem negative_curvature_read (T : FreeMinus ℂ 0) :
    componentRead (negativeVariable 0) T = curvatureCoordinates ((0, T), 0) := by
  rw [negative_componentRead, curvature_zero_coordinates]

/-- Any full zero-spin tensor is the independent scalar input; no chosen numerical
Lambda is identified with any record occurrence. -/
theorem scalar_curvature_read (S : MixedInput ℂ 0 0) :
    componentRead (.inl ()) S =
      curvatureCoordinates ((0, 0), mixedComponent ℂ 0 0 0 0 S) := by
  funext x
  rcases x with u | ⟨j, q⟩
  · cases u
    change componentRead (.inl ()) S (.inl ()) = mixedComponent ℂ 0 0 0 0 S
    exact componentRead_componentVariable (.inl ()) S (0, 0)
  · rw [componentRead_ne_type (.inl ()) S (.inr ⟨j, q⟩)
      (by simp [recordType])]
    cases j with
    | zero =>
        by_cases hc : q.1 = 0 <;>
          simp [curvatureCoordinates, curvatureValue, rowLinear, hc]
    | succ j => rfl

/-- Existing orderedCoefficient on a specified first input and an independent
positive target. Both occurrence slots remain distinct at rank zero. -/
def positiveCoefficient (x : RecordVariable) (r : ℕ)
    (X : MixedInput ℂ (leftValence x) (rightValence x)) (T : FreePlus ℂ r)
    (a b : Index) : FreePlus ℂ r :=
  NormalizedKFullCoefficient.plusCoefficient ![x, positiveVariable r] a b r
    (binaryInputs x (positiveVariable r) X T)

def negativeCoefficient (x : RecordVariable) (r : ℕ)
    (X : MixedInput ℂ (leftValence x) (rightValence x)) (T : FreeMinus ℂ r)
    (a b : Index) : FreeMinus ℂ r :=
  NormalizedKFullCoefficient.minusCoefficient ![x, negativeVariable r] a b r
    (binaryInputs x (negativeVariable r) X T)

private theorem positive_matches (x : RecordVariable) (r : ℕ)
    (X : MixedInput ℂ (leftValence x) (rightValence x)) (T : FreePlus ℂ r)
    (V : CurvatureInput) (hX : componentRead x X = curvatureCoordinates V) (a b : Index) :
    positiveCoefficient x r X T a b =
      NormalizedKIndependentAction.plusCoefficient V r (T, 0) a b := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [positiveCoefficient, NormalizedKFullCoefficient.plus_binary_component]
  change NormalizedKCoefficients.KcoefficientMap a b r (0, (i, j))
      (componentRead x X) (componentRead (positiveVariable r) T) = _
  rw [hX, positive_componentRead]
  rw [NormalizedKIndependentAction.plusCoefficient, mixedComponent_inverse]
  rfl

private theorem negative_matches (x : RecordVariable) (r : ℕ)
    (X : MixedInput ℂ (leftValence x) (rightValence x)) (T : FreeMinus ℂ r)
    (V : CurvatureInput) (hX : componentRead x X = curvatureCoordinates V) (a b : Index) :
    negativeCoefficient x r X T a b =
      NormalizedKIndependentAction.minusCoefficient V r (0, T) a b := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [negativeCoefficient, NormalizedKFullCoefficient.minus_binary_component]
  change NormalizedKCoefficients.KcoefficientMap a b r (1, (j, i))
      (componentRead x X) (componentRead (negativeVariable r) T) = _
  rw [hX, negative_componentRead]
  rw [NormalizedKIndependentAction.minusCoefficient, mixedComponent_inverse]
  rfl

/-- Three literal first-occurrence types; all full targets and ranks, including0. -/
theorem positive_positive (r : ℕ) (X : FreePlus ℂ 0) (T : FreePlus ℂ r) (a b : Index) :
    positiveCoefficient (positiveVariable 0) r X T a b =
      NormalizedKIndependentAction.plusCoefficient ((X, 0), 0) r (T, 0) a b :=
  positive_matches (positiveVariable 0) r X T ((X, 0), 0) (positive_curvature_read X) a b

theorem positive_negative (r : ℕ) (X : FreeMinus ℂ 0) (T : FreePlus ℂ r) (a b : Index) :
    positiveCoefficient (negativeVariable 0) r X T a b =
      NormalizedKIndependentAction.plusCoefficient ((0, X), 0) r (T, 0) a b :=
  positive_matches (negativeVariable 0) r X T ((0, X), 0) (negative_curvature_read X) a b

theorem positive_scalar (r : ℕ) (X : MixedInput ℂ 0 0) (T : FreePlus ℂ r) (a b : Index) :
    positiveCoefficient (.inl ()) r X T a b =
      NormalizedKIndependentAction.plusCoefficient
        ((0, 0), mixedComponent ℂ 0 0 0 0 X) r (T, 0) a b :=
  positive_matches (.inl ()) r X T ((0, 0), mixedComponent ℂ 0 0 0 0 X) (scalar_curvature_read X) a b

theorem negative_positive (r : ℕ) (X : FreePlus ℂ 0) (T : FreeMinus ℂ r) (a b : Index) :
    negativeCoefficient (positiveVariable 0) r X T a b =
      NormalizedKIndependentAction.minusCoefficient ((X, 0), 0) r (0, T) a b :=
  negative_matches (positiveVariable 0) r X T ((X, 0), 0) (positive_curvature_read X) a b

theorem negative_negative (r : ℕ) (X : FreeMinus ℂ 0) (T : FreeMinus ℂ r) (a b : Index) :
    negativeCoefficient (negativeVariable 0) r X T a b =
      NormalizedKIndependentAction.minusCoefficient ((0, X), 0) r (0, T) a b :=
  negative_matches (negativeVariable 0) r X T ((0, X), 0) (negative_curvature_read X) a b

theorem negative_scalar (r : ℕ) (X : MixedInput ℂ 0 0) (T : FreeMinus ℂ r) (a b : Index) :
    negativeCoefficient (.inl ()) r X T a b =
      NormalizedKIndependentAction.minusCoefficient
        ((0, 0), mixedComponent ℂ 0 0 0 0 X) r (0, T) a b :=
  negative_matches (.inl ()) r X T ((0, 0), mixedComponent ℂ 0 0 0 0 X) (scalar_curvature_read X) a b

end ProjectiveTwistorEinsteinGerms.NormalizedKTypedInputs
end
