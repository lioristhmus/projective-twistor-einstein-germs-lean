module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology Classical

/-- The finite-source part of H.5. The source-to-target Cauchy lifts are read from the same
trial, and the D.9 class is used in the actual §5 correction at arbitrary amplitude order.
The (WChart1) extension away from the Čech overlaps is fixed by definition. -/
def T_h_5_d9_executed_finite_trial_v1 : Prop :=
  (∀ {N : ℕ} (trial : GenerationStage (N + 1)) (T_read : SourceStageReadout)
      (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    h5TrialPointMap (strictTrialRebundle trial T_read).lift ε i j =
      ft4PolyTransition trial.point ε i j ∧
    finiteSourceOpticalMatrix (strictTrialRebundle trial T_read).lift ε i j z =
      !![1, 0; 0, strictContactMultiplier trial ε i j z] *
        T_read.lift.fundamental ε i (T_read.lift.hitTime ε i j z) z) ∧
  (∀ (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    finiteSourceState L ε i z 0 ≠ 0 →
    finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0 →
    pI1TrialDefect (h5TrialPointMap L ε i j) (h5TrialState L ε j) (h5TrialState L ε i)
      (finiteSourceOpticalMatrix L ε i j) z = finiteSourceOpticalDefect L ε i j z) ∧
  (∀ {N : ℕ} {P : GenerationPresentation} {trial : GenerationStage (N + 1)}
      {T_read : SourceStageReadout} {r_pt r_dir ρ₀ R : ℝ} {d : ℂ → MPt → ℂ},
    HasSec5StageTrialTheorem55Hyp P trial T_read r_pt r_dir ρ₀ R d →
    ∀ m, h5D9Cochain trial T_read R m =
      trialActualDefectCochain N (strictTrialRebundle trial T_read) m) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
      {N : ℕ} {p : GenerationParam k},
    HasNonCircularSec5TrialStageAt P a E N p → HasH5D9ExecutedStage P a E N p) ∧
  ∃ P : GenerationPresentation, IsP59RepairPresentation P ∧
    (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        a.retained ⊆ U ∧ HasFamilyUniformSec5TranscriptV2 P a E ∧
        ∀ p ∈ U, ∀ N, HasH5D9ExecutedStage P a E N p) ∧
    (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
      ∃ E : Sec5ExecutionTranscript 0,
        HasFamilyUniformSec5TranscriptV2 P (singleGenerationInput Λ a) E ∧
        ∀ N, HasH5D9ExecutedStage P (singleGenerationInput Λ a) E N 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
