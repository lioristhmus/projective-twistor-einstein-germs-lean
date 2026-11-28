module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Provisional finite trial scalar graph analyticity, image/defect/target
readouts, overlap geometry, and lower-stage provisional lift (Section 5,
`MoserShared15` part 5). -/
def T_5_moser_trial_scalar_v1 : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → P9Pt} {x : E}, AnalyticAt ℂ G x → AnalyticAt ℂ (fun v => k5GraphQ (G v)) x) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir),
      AnalyticAt ℂ (F i) (0, q) →
      finiteTrialScalarGraph F i (0, q) ∈ C.overlap i j →
      AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q)) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir),
    finiteTrialScalarImage C F i j (0, q) =
      stagePointJetBody N (stagePointJetEval N (C.point i j)
        (jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, q))))) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir),
    AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q) →
    AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, q))) →
    AnalyticAt ℂ (finiteTrialScalarDefect C F i j) (0, q)) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir),
    AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q) →
    AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, q))) →
    AnalyticAt ℂ (finiteTrialScalarTarget C F i j) (0, q)) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (F : FiniteTrialScalar) (i j : K5Chart) (Y : ℂ → K5Dir),
      AnalyticAt ℂ Y 0 → AnalyticAt ℂ (F i) (0, Y 0) →
      finiteTrialScalarGraph F i (0, Y 0) ∈ C.overlap i j →
      jetTruncVec N (fun ε => finiteTrialScalarImage C F i j (ε, Y ε)) =
        stagePointJetEval N (C.point i j) (jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, Y ε)))) ∧
  (∀ (m : ℕ) (Z : ℂ → P9Pt), AnalyticAt ℂ Z 0 →
    jetTrunc m (fun ε => k5GraphU (Z ε)) = finitePointU (jetTruncVec m Z)) ∧
  (∀ (m : ℕ) {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart)
    (Y : ℂ → K5Dir), AnalyticAt ℂ Y 0 →
    AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, Y 0) →
    AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, Y 0))) →
    jetTrunc m (fun ε => finiteTrialScalarDefect C F i j (ε, Y ε)) =
      finitePointU (jetTruncVec m (fun ε => finiteTrialScalarImage C F i j (ε, Y ε))) -
      finitePointU (jetTruncVec m (fun ε => finiteTrialScalarTarget C F i j (ε, Y ε)))) ∧
  (∀ (R : ℝ) (σ τ : P1P1Chart), IsOpen (p1p1Overlap R σ τ)) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (R : ℝ), 1 < R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    ∀ (σ τ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap R σ τ →
    finiteTrialScalarGraph F σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap →
    let z := finiteTrialScalarGraph F σ.swap (0, trialDirection p)
    let image := finiteTrialScalarImage C F σ.swap τ.swap (0, trialDirection p)
    z ∈ k5Overlap σ.swap τ.swap ∧
      k5GraphQ image = trialDirection (p1p1Coord σ τ p) ∧
      k5GraphQ image ∈ finiteScalarDirectionDomain R) ∧
  (∀ q : K5Dir, trialDirection (q 0, q 1) = q) ∧
  (∀ (R : ℝ) (σ τ : P1P1Chart), IsOpen {q : K5Dir | (q 0, q 1) ∈ p1p1Overlap R σ τ}) ∧
  (∀ {n : ℕ} (f : FiniteScalarFamily n) (i : K5Chart) (q : K5Dir),
    jetTrunc (n + 1) (fun ε => finiteTrialScalarOfLower f i (ε, q)) = jetCoeffLift n (f i q)) ∧
  (∀ (n : ℕ) (C : GenerationStage (n + 1)) (B : GenerationStage n),
    IsFiniteContactStage C → IsFiniteContactStage B →
    (∀ i j, C.overlap i j ⊆ B.overlap i j) →
    (∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d) →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    ∀ (f : FiniteScalarFamily n) (R : ℝ), 1 < R →
    (∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R)) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap) →
    (∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      jetTruncVec n (fun ε => finiteTrialScalarImage B (finiteTrialScalarOfLower f) σ.swap τ.swap (ε, trialDirection p)) =
      jetTruncVec n (fun ε => finiteTrialScalarTarget B (finiteTrialScalarOfLower f) σ.swap τ.swap (ε, trialDirection p))) →
    IsFiniteTrialScalarOn n C (finiteTrialScalarOfLower f) R)

end ProjectiveTwistorEinsteinGerms.Cards
