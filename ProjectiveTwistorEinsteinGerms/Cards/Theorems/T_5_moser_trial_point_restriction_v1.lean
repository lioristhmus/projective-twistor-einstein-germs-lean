module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Point restriction and flat residue compatibility before readout, both for a
bare source execution and for any pair of nested finite contact atlases with
retained independent logarithms (Section 5, `SourcePointRestrictionBeforeReadout`
+ `TrialPointRestrictionFromRetainedLogs`). -/
def T_5_moser_trial_point_restriction_v1 : Prop :=
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k},
    IsSec5SourceExecution P a D → ∀ (n : ℕ) (b : GenerationParam k), b ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ (D (n + 1) b).overlap i j → ∀ (d : Fin 5),
    restriction n ((D (n + 1) b).point i j z d) = (D n b).point i j z d) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {D : GenerationStages k},
    IsSec5SourceExecution P a D → ∀ (N : ℕ) (b : GenerationParam k), b ∈ a.base →
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ (D N b).overlap i j → ∀ (d : Fin 5),
    residue N ((D N b).point i j z d) = k5Transition i j z d) ∧
  (∀ (n : ℕ) (P : GenerationPresentation) (B : GenerationStage n) (C : GenerationStage (n + 1)),
    IsFiniteContactStage B → IsFiniteContactStage C →
    (∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i)) →
    (∀ i j, C.overlap i j ⊆ B.overlap i j) →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z) →
    (∀ i j, P.independent i j → ∀ z ∈ B.overlap i j,
      B.point i j z = generationPointFromLog n (B.logCoeff i j) i j z) →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap j i, ∀ t ≤ n, C.logCoeff i j t z = B.logCoeff i j t z) →
    (∀ i j z, z ∈ B.overlap i j → stagePointJetBody n (B.point i j z) = k5Transition i j z) →
    (∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d) ∧
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z))

end ProjectiveTwistorEinsteinGerms.Cards
