module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingPositionInput
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalInnerTypePartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingTypeSupport

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalInnerTypePartition OriginalGeneratorCoefficientSplit
open OriginalLeadingPositionInput
open OriginalAllTypePositions OrderedSpencerRecursion
open scoped BigOperators

private theorem scalar_component_source (z : RecordVariable) (hz : z = .inl ()) (cd : Index)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    leadingGenerator cd (componentVariable z s) = [] := by
  subst z
  rfl

private theorem leading_record_support (r : ℕ) (q : ProjectionRow r) (cd : Index) :
    typeSupport (leadingGenerator cd (.inr ⟨r, q⟩)) = {[.inr (r + 1, q.1)]} := by
  simp only [leadingGenerator]
  unfold OrderedCandidateWords.leadingWord
  split_ifs <;> rfl

/-- The independent scalar has no original leading inner source. -/
theorem scalar_inner_support (cd : Index) :
    innerTypeSupport (.inl ()) (leadingGenerator cd) = ∅ := by
  classical
  ext u
  simp [innerTypeSupport, Finset.mem_biUnion, componentVariable, leadingGenerator, typeSupport]

/-- The common support of ALL physical components is exactly one
next-rank record type, retaining the original chirality. -/
theorem record_inner_support (r : ℕ) (q : ProjectionRow r) (cd : Index) :
    innerTypeSupport (.inr ⟨r, q⟩) (leadingGenerator cd) =
      {[.inr (r + 1, q.1)]} := by
  classical
  have hf (s : Fin (leftValence (.inr ⟨r, q⟩) + 1) ×
      Fin (rightValence (.inr ⟨r, q⟩) + 1)) :
      typeSupport (leadingGenerator cd (componentVariable (.inr ⟨r, q⟩) s)) =
        {[.inr (r + 1, q.1)]} := by
    have ht := recordType_componentVariable (.inr ⟨r, q⟩) s
    cases hx : componentVariable (.inr ⟨r, q⟩) s with
    | inl u =>
        rw [hx] at ht
        cases ht
    | inr x =>
        rcases x with ⟨j, c, k⟩
        rw [hx] at ht
        change Sum.inr (j, c) = Sum.inr (r, q.1) at ht
        have he := Sum.inr.inj ht
        have hj : j = r := congrArg Prod.fst he
        have hc : c = q.1 := congrArg Prod.snd he
        subst j
        subst c
        exact leading_record_support r (q.1, k) cd
  unfold innerTypeSupport
  simp_rw [hf]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · rintro ⟨s, hs⟩
    exact hs
  · intro hu
    exact ⟨(0, 0), hu⟩

theorem record_inner_type_iff (r : ℕ) (q : ProjectionRow r) (cd : Index) (u : List RecordType) :
    u ∈ innerTypeSupport (.inr ⟨r, q⟩) (leadingGenerator cd) ↔ u = [.inr (r + 1, q.1)] := by
  rw [record_inner_support, Finset.mem_singleton]

/-- The ENTIRE original position observation is zero at a scalar
position, before choosing any final input type or tensor component. -/
theorem scalar_position_moment_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (hz : outer v = .inl ()) (cd : Index) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (positionAt (leadingGenerator cd) v.val (selectedWords (componentWord outer) P)) F =
      0 := by
  rw [wordMoment_positionAt_inner_types, hz, scalar_inner_support, Finset.sum_empty]

/-- The full inner-type sum collapses to the single original next-rank
type. Native position, duplicate terms and coefficient signs stay unchanged. -/
theorem record_position_moment {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (r : ℕ) (q : ProjectionRow r) (hz : outer v = .inr ⟨r, q⟩)
    (cd : Index) (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (positionAt (leadingGenerator cd) v.val (selectedWords (componentWord outer) P)) F =
      wordMoment (positionPart outer (representativeWord [.inr (r + 1, q.1)]) v
        (leadingGenerator cd) P) F := by
  classical
  rw [wordMoment_positionAt_inner_types, hz, record_inner_support, Finset.sum_singleton]

/-- Zero scalar contribution on EVERY independent full final-word
tensor input, with arbitrary inner arity and no diagonal restriction. -/
theorem scalar_position_coefficient_zero {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (hz : outer v = .inl ()) (z : Fin c → RecordVariable)
    (cd : Index) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z n m
      (fun k => positionPart outer inner v (leadingGenerator cd) (P k)) V = 0 := by
  have hd (s : Fin (leftValence (outer v) + 1) × Fin (rightValence (outer v) + 1)) :
      leadingGenerator cd (componentVariable (outer v) s) = [] := by
    exact scalar_component_source (outer v) hz cd s
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, map_zero, wordMoment_positionPart]
  simp only [hd, wordCoefficient, List.map_nil, List.sum_nil,
    mul_zero, zero_smul, Finset.sum_const_zero]

end ProjectiveTwistorEinsteinGerms.OriginalLeadingTypeSupport
end
