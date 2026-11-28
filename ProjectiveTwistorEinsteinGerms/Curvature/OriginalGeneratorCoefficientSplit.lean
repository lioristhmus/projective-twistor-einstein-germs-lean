module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalFinalTypeCoefficient
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalGroupedSpencerCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalGeneratorCoefficientSplit

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalGroupedSpencerCoefficient OrderedSpencerLinear OrderedSpencerRecursion
open scoped BigOperators

/-- The SAME original highest linear part; the independent scalar
generator is zero. No input word or coefficient is changed. -/
def leadingGenerator (a : Index) : RecordVariable → Expansion RecordVariable
  | .inl _ => []
  | .inr ⟨j, q⟩ => OrderedCandidateWords.leadingWord a j q

def recursiveGenerator (R : Family) (a : Index) : RecordVariable → Expansion RecordVariable
  | .inl _ => []
  | .inr ⟨j, q⟩ => R a j q

theorem generator_append (R : Family) (a : Index) (z : RecordVariable) :
    generator R a z = leadingGenerator a z ++ recursiveGenerator R a z := by
  rcases z with u | ⟨j, q⟩ <;> rfl

/-- Exact observations of the original position piece split additively
in the inner source. Only additive summands are regrouped; the original
prefix/inner/suffix order, coefficients and multiplicities are unchanged. -/
theorem wordMoment_position_inner_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a b : ℕ} (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D E : RecordVariable → Expansion RecordVariable)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (positionPart outer inner v (fun z => D z ++ E z) P) F =
      wordMoment (positionPart outer inner v D P) F +
        wordMoment (positionPart outer inner v E P) F := by
  classical
  rw [wordMoment_positionPart, wordMoment_positionPart, wordMoment_positionPart]
  simp_rw [wordCoefficient_append, mul_add, add_smul, Finset.sum_add_distrib]

/-- The split holds on EVERY independent full tensor input in its
original ordered final type, without a diagonal or noncancellation premise. -/
theorem orderedCoefficient_position_inner_append {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D E : RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z n m (fun k => positionPart outer inner v (fun x => D x ++ E x) (P k)) V =
      orderedCoefficient z n m (fun k => positionPart outer inner v D (P k)) V +
        orderedCoefficient z n m (fun k => positionPart outer inner v E (P k)) V := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, map_add, orderedCoefficient_component_read,
    orderedCoefficient_component_read, wordMoment_position_inner_append]

/-- Direct split of the ACTUAL original generator coefficient into its
unchanged leading part and the SAME stage-Q part at the SAME position. -/
theorem original_generator_position_split {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable) (R : Family) (cd : Index)
    (n m : ℕ) (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z n m (fun k => positionPart outer inner v (generator R cd) (P k)) V =
      orderedCoefficient z n m (fun k => positionPart outer inner v (leadingGenerator cd) (P k)) V +
        orderedCoefficient z n m
          (fun k => positionPart outer inner v (recursiveGenerator R cd) (P k)) V := by
  have hd : generator R cd = (fun x => leadingGenerator cd x ++ recursiveGenerator R cd x) :=
    funext (generator_append R cd)
  rw [hd, orderedCoefficient_position_inner_append]

theorem recursiveGenerator_stage (N t : ℕ) (cd : Index) (q : ProjectionRow t) (ht : t ≤ N) :
    recursiveGenerator (stage N) cd (.inr ⟨t, q⟩) = recursiveWord cd t q := by
  exact stage_diagonal N t cd q ht

/-- Q0 is the original empty LIST in every stage, so its nonlinear
insertion never needs a positive-rank ABC assumption. -/
theorem recursiveGenerator_zero_rank (N : ℕ) (cd : Index) (q : ProjectionRow 0) :
    recursiveGenerator (stage N) cd (.inr ⟨0, q⟩) = [] := by
  exact (recursiveGenerator_stage N 0 cd q (Nat.zero_le N)).trans (recursive_zero cd q)

/-- The SAME original positive lower-rank full tensor coefficient.
Only the dummy component label of the selected record is arbitrary. -/
theorem original_positive_correction_coefficient {a : ℕ} (inner : Fin a → RecordVariable)
    (N t : ℕ) (ht : t ≤ N) (cd : Index) (q : Fin (t + 5) × Fin (t + 1))
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) :
    orderedCoefficient inner (t + 4) t
        (fun s => recursiveGenerator (stage N) cd
          (componentVariable (.inr ⟨t, ((0 : Fin 2), q)⟩) s)) V =
      orderedCoefficient inner (t + 4) t (fun s => recursiveWord cd t ((0 : Fin 2), s)) V := by
  have hf : (fun s : Fin (t + 5) × Fin (t + 1) =>
      recursiveGenerator (stage N) cd (componentVariable (.inr ⟨t, ((0 : Fin 2), q)⟩) s)) =
        (fun s => recursiveWord cd t ((0 : Fin 2), s)) := by
    funext s
    exact recursiveGenerator_stage N t cd ((0 : Fin 2), s) ht
  rw [hf]

/-- Original negative physical component swap and both independent
spin factors are retained on EVERY full input. -/
theorem original_negative_correction_coefficient {a : ℕ} (inner : Fin a → RecordVariable)
    (N t : ℕ) (ht : t ≤ N) (cd : Index) (q : Fin (t + 5) × Fin (t + 1))
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) :
    orderedCoefficient inner t (t + 4)
        (fun s => recursiveGenerator (stage N) cd
          (componentVariable (.inr ⟨t, ((1 : Fin 2), q)⟩) s)) V =
      orderedCoefficient inner t (t + 4)
        (fun s => recursiveWord cd t ((1 : Fin 2), (s.2, s.1))) V := by
  have hf : (fun s : Fin (t + 1) × Fin (t + 5) =>
      recursiveGenerator (stage N) cd (componentVariable (.inr ⟨t, ((1 : Fin 2), q)⟩) s)) =
        (fun s => recursiveWord cd t ((1 : Fin 2), (s.2, s.1))) := by
    funext s
    exact recursiveGenerator_stage N t cd ((1 : Fin 2), (s.2, s.1)) ht
  rw [hf]

end ProjectiveTwistorEinsteinGerms.OriginalGeneratorCoefficientSplit
end
