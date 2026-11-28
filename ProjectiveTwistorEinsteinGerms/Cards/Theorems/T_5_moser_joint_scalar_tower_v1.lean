module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric

/-- Joint finite scalar induction step, finite history, germ tower, and single
local trial normalized scalar step on nested finite contact atlases (Section 5,
`TranscriptFiniteJointScalarHistory` .. `LocalTrialNormalizedScalarStep`). -/
def T_5_moser_joint_scalar_tower_v1 : Prop :=
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E → ∀ (b : GenerationParam k), b ∈ a.base → ∀ (n : ℕ),
    let B := E.stage n b
    let C := E.stage (n + 1) b
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ U : Set MPt, IsOpen U → U ⊆ ball (0 : MPt) δ →
        ∀ f : SpatialFiniteScalarFamily n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ finiteScalarDirectionDomain R)) →
          (∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => finiteTrialScalarImage B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p)) =
            jetTruncVec n (fun ε => finiteTrialScalarTarget B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p))) →
          ∃ f' : SpatialFiniteScalarFamily (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ finiteScalarDirectionDomain r)) ∧
            ∀ x ∈ U,
              IsNormalizedFiniteScalarFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              ∀ i q, restriction n (f' i x q) = f i x q) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E → ∀ (b : GenerationParam k), b ∈ a.base → ∀ (N : ℕ),
    (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∃ f : SpatialFiniteScalarFamily 0,
      IsJointNormalizedFiniteScalarFamilyOn (E.stage 0 b) f (ball (0 : MPt) δ) R) →
    (∀ m ≤ N, ∀ (f : FiniteScalarFamily m) (x : MPt) (R : ℝ), 1 < R →
      IsNormalizedFiniteScalarFamilyOn (E.stage m b) f x R → HasFiniteScalarGraphAction (E.stage m b) f R) →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∃ F : (m : ℕ) → SpatialFiniteScalarFamily m,
      HasJointFiniteScalarGraphHistoryOn (fun m => E.stage m b) (ball (0 : MPt) δ) R N F) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E → ∀ (b : GenerationParam k), b ∈ a.base →
    ∀ (δ₀ R₀ : ℝ), 0 < δ₀ → 1 < R₀ → ∀ (seed : SpatialFiniteScalarFamily 0),
    IsJointNormalizedFiniteScalarFamilyOn (E.stage 0 b) seed (ball (0 : MPt) δ₀) R₀ →
    (∀ m, ∀ (f : FiniteScalarFamily m) (x : MPt) (R : ℝ), 1 < R →
      IsNormalizedFiniteScalarFamilyOn (E.stage m b) f x R → HasFiniteScalarGraphAction (E.stage m b) f R) →
    ∃ F : (n : ℕ) → JointFiniteScalarRepresentative (E.stage n b),
      (F 0).baseRadius = δ₀ ∧ (F 0).directionRadius = R₀ ∧ (F 0).scalar = seed ∧
      ∀ n, HasJointFiniteScalarRestriction (F n) (F (n + 1))) ∧
  (∀ (n : ℕ) (B : GenerationStage n) (C : GenerationStage (n + 1)),
    IsFiniteContactStage B → IsFiniteContactStage C →
    (∀ i j, C.overlap i j ⊆ B.overlap i j) →
    (∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d) →
    (∀ i j z, z ∈ B.overlap i j → stagePointJetBody n (B.point i j z) = k5Transition i j z) →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ U : Set MPt, IsOpen U → U ⊆ ball (0 : MPt) δ →
        ∀ f : SpatialFiniteScalarFamily n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ finiteScalarDirectionDomain R)) →
          (∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => finiteTrialScalarImage B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p)) =
            jetTruncVec n (fun ε => finiteTrialScalarTarget B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p))) →
          ∃ f' : SpatialFiniteScalarFamily (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ finiteScalarDirectionDomain r)) ∧
            ∀ x ∈ U,
              IsNormalizedFiniteScalarFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              ∀ i q, restriction n (f' i x q) = f i x q)

end ProjectiveTwistorEinsteinGerms.Cards
