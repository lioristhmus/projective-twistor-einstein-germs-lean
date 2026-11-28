module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedNativePositionTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedNonlinearFinalTypeTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient OriginalFinalTypeCoefficient
open InlineCoefficientTransport OriginalPositionSpencerTransfer NormalizedNativePositionTransfer
open NativeABCInsertionBound ActualABCAssembly ABCAtomicMass ActualContractionTensor
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge

/-- Exactly the original M/Jstar/tau image of the normalized nonlinear
positional full coefficient; every final input position is independent. -/
def normalizedImage {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r N n m : ℕ) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → MixedInput ℂ (n + 2) (m + 2) :=
  MInput (n + 1) (m + 1) (JAdjointInput (n + 1) (m + 1)
    (tau (n + 1) (m + 1) (doubleReadout (n + 1) (m + 1)
      (normalizedPositionSource outer inner v z r N n m row V))))

private theorem actual_image_zero (n m : ℕ) :
    MInput n m (JAdjointInput n m (tau n m (doubleReadout n m
      (0 : Index → Index → MixedInput ℂ n m)))) = 0 := by
  have hd : doubleReadout n m (0 : Index → Index → MixedInput ℂ n m) = 0 := by
    exact (OrderedSpencerLinear.doubleReadoutLinear n m).map_zero
  have hJ : JAdjointInput n m (0 : EuclideanSpace ℂ (DoubleIndex n m)) = 0 := by
    exact (OrderedSpencerLinear.adjointLinear n m).map_zero
  have hM : MInput n m (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    simpa only [OrderedSpencerLinear.inverseLinear_actual] using
      (OrderedSpencerLinear.inverseLinear n m).map_zero
  rw [hd, map_zero, hJ, hM]

theorem normalizedImage_from_zero {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r N n m : ℕ)
    (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (h : normalizedPositionSource outer inner v z r N n m row V = 0) :
    normalizedImage outer inner v z r N n m row V = 0 := by
  unfold normalizedImage
  rw [h]
  exact actual_image_zero (n + 1) (m + 1)

/-- Wrong final type or arity is an actual zero image, without an input
rank budget, nonzero premise, or replacement of the original operator. -/
theorem normalizedImage_mismatched_zero {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r N n m : ℕ)
    (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (h : List.ofFn (fun i => recordType (z i)) ≠
      List.ofFn (fun i => recordType (wordAt v outer inner i)))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    normalizedImage outer inner v z r N n m row V = 0 := by
  apply normalizedImage_from_zero outer inner v z r N n m row V
  exact positionSource_mismatched_zero outer inner v z
    (fun cd => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd)
    n m (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) h V

/-- The prior-rank ABC evaluations are the only representation premises.
Native positivity/strict lower rank/outer valence are DERIVED from the
same actual nonzero contribution when one exists; otherwise use zero E.
No nonzero full input or coefficient pair is supplied as a hypothesis. -/
theorem exists_matching_nonlinear {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + b) → RecordVariable)
    (hfinal : ∀ i, recordType (wordAt v outer inner i) = recordType (z i))
    (r t N : ℕ) (outerNegative innerNegative : Bool) (hN : r - 1 ≤ N)
    (row : (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner))
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (outer v) s)) W = castTensor hp.symm hq.symm (assemble C W cd)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V = normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V) ∧
      mass E ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  classical
  by_cases hz : ∀ V, normalizedPositionSource outer inner v z r N
      (outerLeft r outerNegative) (outerRight r outerNegative) row V = 0
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
          (outerRight r outerNegative + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero, normalizedImage_from_zero outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V (hz V)]
    · rw [mass_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg B)) (mass_nonneg C)
    · rw [mass_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg B)) (mass_nonneg C)
  · obtain ⟨V, hV⟩ : ∃ V, normalizedPositionSource outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V ≠ 0 := by
      by_contra hn
      apply hz
      intro V
      by_contra h
      exact hn ⟨V, h⟩
    obtain ⟨cd, ab, hpos⟩ : ∃ cd ab, normalizedPositionSource outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V cd ab ≠ 0 := by
      by_contra hn
      apply hV
      funext cd ab
      by_contra h
      exact hn ⟨cd, ab, h⟩
    exact exists_eligible_position_transfer outer inner v z hfinal r t N outerNegative innerNegative
      hN row cinner htype hp hq B C hB hC V cd ab hpos

/-- Every final word/arity and every zero branch, uniformly in ALL full
input tensors. The original15/(t+1) and paper2^24/(t+1) masses remain. -/
theorem exists_nonlinear_all_final_types {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r t N : ℕ) (outerNegative innerNegative : Bool) (hN : r - 1 ≤ N)
    (row : (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner))
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (outer v) s)) W = castTensor hp.symm hq.symm (assemble C W cd)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V = normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V) ∧
      mass E ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  classical
  by_cases he : List.ofFn (fun i => recordType (z i)) =
      List.ofFn (fun i => recordType (wordAt v outer inner i))
  · have hd : d = a + b := by
      simpa only [List.length_ofFn] using congrArg List.length he
    subst d
    have hf := List.ofFn_injective he
    exact exists_matching_nonlinear outer inner v z (fun i => congrFun hf.symm i)
      r t N outerNegative innerNegative hN row cinner htype hp hq B C hB hC
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
          (outerRight r outerNegative + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero, normalizedImage_mismatched_zero outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row he V]
    · rw [mass_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg B)) (mass_nonneg C)
    · rw [mass_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg B)) (mass_nonneg C)

/-- Zero-extended budgets BEFORE the common finite outer/inner type sums.
No cost is assigned to a type or arity which contributes the zero map. -/
theorem exists_nonlinear_with_type_budget {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r t N : ℕ) (outerNegative innerNegative : Bool) (hN : r - 1 ≤ N)
    (row : (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → ProjectionRow (r - 1))
    (cinner : Fin 2) (htype : recordType (outer v) = .inr (t, cinner))
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (outer v) s)) W = castTensor hp.symm hq.symm (assemble C W cd)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V = normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V) ∧
      mass E ≤ (if List.ofFn (fun i => recordType (z i)) =
        List.ofFn (fun i => recordType (wordAt v outer inner i))
        then (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C else 0) ∧
      mass E ≤ (if List.ofFn (fun i => recordType (z i)) =
        List.ofFn (fun i => recordType (wordAt v outer inner i))
        then ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C else 0) := by
  classical
  by_cases he : List.ofFn (fun i => recordType (z i)) =
      List.ofFn (fun i => recordType (wordAt v outer inner i))
  · obtain ⟨E, hE, hm, hpaper⟩ := exists_nonlinear_all_final_types outer inner v z
      r t N outerNegative innerNegative hN row cinner htype hp hq B C hB hC
    exact ⟨E, hE, by simpa only [ite_eq_left he] using hm,
      by simpa only [ite_eq_left he] using hpaper⟩
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
          (outerRight r outerNegative + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero, normalizedImage_mismatched_zero outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row he V]
    · simp only [mass_zero, ite_eq_right he, le_refl]
    · simp only [mass_zero, ite_eq_right he, le_refl]

end ProjectiveTwistorEinsteinGerms.NormalizedNonlinearFinalTypeTransfer
end
