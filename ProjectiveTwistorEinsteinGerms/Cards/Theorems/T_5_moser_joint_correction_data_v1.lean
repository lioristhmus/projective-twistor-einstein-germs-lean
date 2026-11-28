module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Joint analyticity of the generation graph family, joint holomorphy of the
provisional scalar residual, fibre evaluation of a joint primitive, and joint
holomorphy of the highest-order scalar correction (Section 5,
`FiniteJointScalarCorrectionData`). -/
def T_5_moser_joint_correction_data_v1 : Prop :=
  (∀ {N : ℕ} (C : GenerationStage N) (i : K5Chart) (U : Set (MPt × K5Dir)), IsOpen U →
    JetHolomorphicOn N (fun b : MPt × K5Dir => C.graph i b.1 b.2) U →
    ∀ y : ℂ × (MPt × K5Dir), y.2 ∈ U →
    AnalyticAt ℂ (generationGraphFamily C i) y) ∧
  (∀ {n : ℕ} (_B : GenerationStage n) (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∀ (f : SpatialFiniteScalarFamily n) (P : Set MPt), IsOpen P → ∀ (R : ℝ), 1 < R →
    (∀ l, JetHolomorphicOn n (fun y : MPt × K5Dir => f l y.1 y.2) (P ×ˢ finiteScalarDirectionDomain R)) →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) →
    (∀ x ∈ P, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f l x)) σ.swap (0, trialDirection p) ∈
        C.overlap σ.swap τ.swap) →
    IsP1P1Family1 P R (fun σ τ x p => finiteTrialScalarResidual n C
      (finiteTrialScalarOfLower (fun l => f l x)) σ τ p)) ∧
  (∀ {P : Set MPt} {r : ℝ} (g : P1P1Chart → MPt → ℂ × ℂ → ℂ),
    IsP1P1Family0 P r g → ∀ {x : MPt}, x ∈ P → IsP1P1Cochain0 r (fun σ => g σ x)) ∧
  (∀ {n : ℕ} (f : SpatialFiniteScalarFamily n) (g : P1P1Chart → MPt → ℂ × ℂ → ℂ)
    (P : Set MPt) {r R : ℝ}, r ≤ R →
    (∀ i, JetHolomorphicOn n (fun u : MPt × K5Dir => f i u.1 u.2)
      (P ×ˢ finiteScalarDirectionDomain R)) →
    IsP1P1Family0 P r g → ∀ i : K5Chart,
    JetHolomorphicOn (n + 1) (fun u : MPt × K5Dir => finiteJointScalarCorrectHighest f g i u.1 u.2)
      (P ×ˢ finiteScalarDirectionDomain r))

end ProjectiveTwistorEinsteinGerms.Cards
