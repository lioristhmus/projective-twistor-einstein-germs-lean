module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerRecursion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedSpencerFidelity

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedSpencerLinear OriginalRecordPolynomialIdentities
open OriginalRecordHorizontal OriginalHorizontalHighestInsertion

/-- The generator mechanics, zero scalar and leading insertion are unchanged. -/
theorem generator_eq (R : NormalizedSpencerCore.Family) (a : Index) (z : RecordVariable) :
    NormalizedSpencerCore.generator R a z = OrderedSpencerRecursion.generator R a z := rfl

/-- Equality after commutative aggregation only, with every original record variable. -/
theorem aggregate_curvature_eq (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (NormalizedKWords.KWord a b r q) =
      aggregate (OrderedSpencerSource.KWord a b r q) := by
  rw [NormalizedKWords.aggregate_KWord, OrderedSpencerSource.aggregate_K]

theorem aggregate_positiveSource_eq (R : NormalizedSpencerCore.Family) (r : ℕ)
    (s : SourceCoordinates (r + 4) r) :
    aggregate (NormalizedSpencerCore.positiveSource R r s) =
      aggregate (OrderedSpencerRecursion.positiveSource R r s) := by
  change evaluate MvPolynomial.X (subtract _ _) = evaluate MvPolynomial.X (subtract _ _)
  rw [evaluate_subtract, evaluate_subtract]
  exact congrArg (fun k : RecordPolynomial =>
    aggregate (derive (OrderedSpencerRecursion.generator R s.2.1)
      (R s.1 r ((0 : Fin 2), s.2.2))) - k)
    (aggregate_curvature_eq s.1 s.2.1 r ((0 : Fin 2), s.2.2))

theorem aggregate_negativeSource_eq (R : NormalizedSpencerCore.Family) (r : ℕ)
    (s : SourceCoordinates r (r + 4)) :
    aggregate (NormalizedSpencerCore.negativeSource R r s) =
      aggregate (OrderedSpencerRecursion.negativeSource R r s) := by
  change evaluate MvPolynomial.X (subtract _ _) = evaluate MvPolynomial.X (subtract _ _)
  rw [evaluate_subtract, evaluate_subtract]
  exact congrArg (fun k : RecordPolynomial =>
    aggregate (derive (OrderedSpencerRecursion.generator R s.2.1)
      (R s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))) - k)
    (aggregate_curvature_eq s.1 s.2.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))

/-- The original M/Jstar/tau step and negative physical swap are retained. -/
theorem aggregate_step_eq (R : NormalizedSpencerCore.Family) (r : ℕ) (a : Index)
    (q : ProjectionRow (r + 1)) :
    aggregate (NormalizedSpencerCore.step R r a q) =
      aggregate (OrderedSpencerRecursion.step R r a q) := by
  rcases q with ⟨c, k⟩
  fin_cases c
  · change aggregate (spencerWords (r + 4) r (NormalizedSpencerCore.positiveSource R r) (a, k)) =
      aggregate (spencerWords (r + 4) r (OrderedSpencerRecursion.positiveSource R r) (a, k))
    exact OrderedSpencerRecursion.aggregate_spencer_congr _ _ _ _
      (aggregate_positiveSource_eq R r) _
  · change aggregate (spencerWords r (r + 4) (NormalizedSpencerCore.negativeSource R r)
        (a, (k.2, k.1))) =
      aggregate (spencerWords r (r + 4) (OrderedSpencerRecursion.negativeSource R r)
        (a, (k.2, k.1)))
    exact OrderedSpencerRecursion.aggregate_spencer_congr _ _ _ _
      (aggregate_negativeSource_eq R r) _

/-- All finite stages match the original QRecord through their constructed rank.
This does not assert literal stage-LIST equality. -/
theorem stage_correct (n : ℕ) :
    OrderedSpencerRecursion.Correct (NormalizedSpencerCore.stage n) n := by
  induction n with
  | zero =>
      intro a j q hj
      have he : j = 0 := by omega
      subst j
      exact (QRecord_zero a q).symm
  | succ n ih =>
      intro a j q hj
      by_cases he : j = n + 1
      · subst j
        have h := (aggregate_step_eq (NormalizedSpencerCore.stage n) n a q).trans
          (OrderedSpencerRecursion.step_correct (NormalizedSpencerCore.stage n)
            (NormalizedSpencerCore.stage_properties n).1
            (NormalizedSpencerCore.stage_properties n).2 n ih a q)
        simpa only [NormalizedSpencerCore.stage, dite_true] using h
      · have hle : j ≤ n := by omega
        simpa only [NormalizedSpencerCore.stage, dite_eq_right he] using ih a j q hle

/-- Same original polynomial, without adding any consistency premise. -/
theorem aggregate_recursive (a : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (NormalizedSpencerCore.recursiveWord a r q) = QRecord a r q :=
  stage_correct r a r q (Nat.le_refl r)

theorem aggregate_recursive_eq_original (a : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (NormalizedSpencerCore.recursiveWord a r q) =
      aggregate (OrderedSpencerRecursion.recursiveWord a r q) := by
  rw [aggregate_recursive, OrderedSpencerRecursion.aggregate_recursive]

/-- Every original free-list input and independent Lambda, at all ranks/chiralities. -/
theorem evaluate_recursive (U : FreeLists ℂ) (Λ : ℂ) (a : Index) (r : ℕ)
    (q : ProjectionRow r) :
    evaluate (recordAssignment U Λ) (NormalizedSpencerCore.recursiveWord a r q) =
      recordEvaluation U Λ (QRecord a r q) := by
  rw [OriginalOrderedSpencerStep.evaluate_record, aggregate_recursive]

theorem evaluate_recursive_eq_original (U : FreeLists ℂ) (Λ : ℂ) (a : Index) (r : ℕ)
    (q : ProjectionRow r) :
    evaluate (recordAssignment U Λ) (NormalizedSpencerCore.recursiveWord a r q) =
      evaluate (recordAssignment U Λ) (OrderedSpencerRecursion.recursiveWord a r q) := by
  rw [evaluate_recursive, OriginalOrderedSpencerStep.evaluate_record,
    OrderedSpencerRecursion.aggregate_recursive]

end ProjectiveTwistorEinsteinGerms.NormalizedSpencerFidelity
end

