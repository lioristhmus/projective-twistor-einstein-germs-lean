module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Top-order scalar evaluation, amplitude-coefficient analyticity, residual
readout at the body, directed Čech cocycle of the provisional trial scalar
residual, and provisional transcript cocycle (Section 5,
`FiniteScalarHighestEvaluation` .. `TranscriptProvisionalScalarResidual`). -/
def T_5_moser_trial_scalar_cech_v1 : Prop :=
  (∀ (n : ℕ) (f g : K5Dir → JetAlgebra (n + 1)) {U : Set K5Dir}, IsOpen U →
    JetHolomorphicOn (n + 1) f U → JetHolomorphicOn (n + 1) g U →
    (∀ q ∈ U, restriction n (f q) = restriction n (g q)) →
    ∀ (Y : ℂ → K5Dir), AnalyticAt ℂ Y 0 → Y 0 ∈ U →
    jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (Y ε)) ε) -
      jetTrunc (n + 1) (fun ε => jetLift (n + 1) (g (Y ε)) ε) =
        f (Y 0) - g (Y 0)) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (D : ℂ × E → ℂ) (q : E), AnalyticAt ℂ D (0, q) →
    AnalyticAt ℂ (fun p => ampTaylorCoeff (fun ε => D (ε, p)) n) q) ∧
  (∀ (n : ℕ) (D : ℂ × K5Dir → ℂ) (Y : ℂ → K5Dir),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ D (0, Y 0) →
    (∀ᶠ p in 𝓝 (Y 0), jetTrunc n (fun ε => D (ε, p)) = 0) →
    jetTrunc (n + 1) (fun ε => D (ε, Y ε)) = jetTrunc (n + 1) (fun ε => D (ε, Y 0))) ∧
  (∀ (n : ℕ) (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∀ (F : FiniteTrialScalar) (R : ℝ), 1 < R → IsFiniteTrialScalarOn n C F R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    IsP1P1Cochain1 R (finiteTrialScalarResidual n C F) ∧
    IsP1P1Cocycle1 1 1 R (finiteTrialScalarResidual n C F)) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E →
    ∀ (b : GenerationParam k), b ∈ a.base →
    ∀ (n : ℕ) (f : FiniteScalarFamily n) (R : ℝ), 1 < R →
    let B := E.stage n b
    let C := E.stage (n + 1) b
    let F := finiteTrialScalarOfLower f
    (∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R)) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph F σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      jetTruncVec n (fun ε => finiteTrialScalarImage B F σ.swap τ.swap (ε, trialDirection p)) =
      jetTruncVec n (fun ε => finiteTrialScalarTarget B F σ.swap τ.swap (ε, trialDirection p))) →
    IsFiniteTrialScalarOn n C F R ∧
      IsP1P1Cochain1 R (finiteTrialScalarResidual n C F) ∧
      IsP1P1Cocycle1 1 1 R (finiteTrialScalarResidual n C F))

end ProjectiveTwistorEinsteinGerms.Cards
