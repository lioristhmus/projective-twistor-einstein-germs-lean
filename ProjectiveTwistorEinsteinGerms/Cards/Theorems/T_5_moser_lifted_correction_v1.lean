module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Lifted finite scalar edge readout, highest-order scalar correction data,
and repair of the finite scalar graph action from a Čech primitive
(Section 5, `FiniteScalarLiftedEdge` + `FiniteScalarHighestCorrectionAction`). -/
def T_5_moser_lifted_correction_v1 : Prop :=
  (∀ {r R : ℝ}, r ≤ R → finiteScalarDirectionDomain r ⊆ finiteScalarDirectionDomain R) ∧
  (∀ {r R : ℝ}, 1 < r → r < R → ∀ {σ τ : P1P1Chart}, p1p1Overlap r σ τ ⊆ p1p1Overlap R σ τ) ∧
  (∀ {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (i : K5Chart) (q : K5Dir),
    restriction n (finiteScalarCorrectHighest f g i q) = f i q) ∧
  (∀ {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) {r R : ℝ}, r ≤ R →
    (∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R)) →
    IsP1P1Cochain0 r g → ∀ i : K5Chart,
    JetHolomorphicOn (n + 1) (finiteScalarCorrectHighest f g i) (finiteScalarDirectionDomain r)) ∧
  (∀ {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ),
    (∀ a b : Bool, g (false, false) ((if a then 1 else 0), (if b then 1 else 0)) = 0) →
    ∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
      finiteScalarCorrectHighest f g (false, false) q = jetCoeffLift n (f (false, false) q)) ∧
  (∀ {n : ℕ} (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (x : MPt),
    finiteScalarFourEvaluation (f (false, false)) = (fun o => algebraMap ℂ (JetAlgebra n) (x o)) →
    (∀ a b : Bool, g (false, false) ((if a then 1 else 0), (if b then 1 else 0)) = 0) →
    finiteScalarFourEvaluation (finiteScalarCorrectHighest f g (false, false)) =
      fun o => algebraMap ℂ (JetAlgebra (n + 1)) (x o)) ∧
  (∀ {n : ℕ} (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∀ (f : FiniteScalarFamily n) (R : ℝ), 1 < R →
    IsFiniteTrialScalarOn n C (finiteTrialScalarOfLower f) R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    ∀ (σ τ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap R σ τ →
    IsFiniteScalarLiftEdgeAt n C f σ τ p) ∧
  (∀ {n : ℕ} (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∀ (f : FiniteScalarFamily n) (g : P1P1Chart → ℂ × ℂ → ℂ) (r R : ℝ), 1 < r → r ≤ R →
    (∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R)) →
    IsP1P1Cochain0 r g →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    ∀ (σ τ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap r σ τ →
    IsFiniteScalarLiftEdgeAt n C f σ τ p →
    finiteTrialScalarResidual n C (finiteTrialScalarOfLower f) σ τ p = p1p1CechDelta0 1 1 g σ τ p →
    FiniteScalarFamilyActionAt C (finiteScalarCorrectHighest f g) σ τ p)

end ProjectiveTwistorEinsteinGerms.Cards
