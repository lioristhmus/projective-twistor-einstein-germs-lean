module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Flat Base Stage and §5 Step-Parts Reduction Helpers (Section 5, v1)

Bundles the base-stage validity (`ft2_base_stage`, `ft2_base_marked`, `ft2_base_analytic`),
the family-step induction assembly (`sec5_transcript_exists_of_family_steps_out`), and the
stored-field / optical-class / trial-curvature fill reductions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude
open scoped Topology

def T_5_ft14_base_stage_v1 : Prop :=
  -- (1) Base stage satisfies `IsSec5BaseStage`
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k),
    IsSec5BaseStage P a p ft2BaseStage ft2Readout) ∧
  -- (2) Base stage marked readout metric at order 0
  IsSec5ReadoutMarked 0 ft2Readout ∧
  -- (3) Base stage amplitude analyticity
  IsAnalyticSourceReadout ft2BaseStage ft2Readout ∧
  -- (4) Family-step induction with step-output predicate `Q`
  (∀ {k : ℕ} (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (a : GenerationInput k)
      (J : (N : ℕ) → (GenerationParam k → GenerationStage N × SourceStageReadout) → Prop)
      (Q : (N : ℕ) → GenerationParam k → GenerationStage N → SourceStageReadout →
        Sec5StepOutput N → Prop),
      (∃ S : GenerationParam k → GenerationStage 0 × SourceStageReadout,
        (∀ p ∈ a.base, IsSec5BaseStage P a p (S p).1 (S p).2) ∧ J 0 S) →
      (∀ (N : ℕ) (S : GenerationParam k → GenerationStage N × SourceStageReadout),
        (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) → J N S →
        ∃ O : GenerationParam k → Sec5StepOutput N,
          (∀ p ∈ a.base, IsSec5Step P a p (S p).1 (O p) ∧ Q N p (S p).1 (S p).2 (O p)) ∧
          J (N + 1) (fun p => ((O p).next, (O p).nextReadout))) →
      ∃ E : Sec5ExecutionTranscript k,
        HasSec5ExecutionTranscript P a E ∧ HasSec5TranscriptSupplementCore P a E ∧
        (∀ N, J N (fun p => (E.stage N p, E.readout N p))) ∧
        ∀ p ∈ a.base, ∀ N, ∃ O : Sec5StepOutput N, Q N p (E.stage N p) (E.readout N p) O ∧
          O.next = E.stage (N + 1) p ∧ O.nextReadout = E.readout (N + 1) p ∧
          O.zeroLift = E.zeroLift N p ∧ O.trial = E.trial N p ∧
          O.trialReadout = E.trialReadout N p ∧ O.beforeConstant = E.beforeConstant N p ∧
          O.beforeConstantReadout = E.beforeConstantReadout N p) ∧
  -- (5) Stored-field fill reduction (`ft3_step_of_core_parts`)
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N},
    Sec5StepRepair P a p previous O → Sec5StepTrialReadout previous O →
    Sec5StepTrialCurvature O → Sec5StepCorrectedAtlas P a p previous O →
    Sec5StepBeforeConstantCore previous O → Sec5StepConstantCorrectionCore a p O →
    IsSec5Step P a p previous (ft3FillStoredFields previous O) ∧
      IsSec5ReadoutMarked (N + 1) (ft3FillStoredFields previous O).nextReadout) ∧
  -- (6) Optical-class fill reduction (`ft3_core_parts_of_reduced`)
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N},
    Sec5StepRepair P a p previous O → Sec5StepTrialReadout previous O →
    Sec5StepTrialCurvatureCore O → Sec5StepCorrectedAtlasCore P a p previous O →
    Sec5StepBeforeConstantCore previous O → Sec5StepConstantCorrectionCore a p O →
    Sec5StepRepair P a p previous (ft3FillOpticalClass O) ∧
      Sec5StepTrialReadout previous (ft3FillOpticalClass O) ∧
      Sec5StepTrialCurvature (ft3FillOpticalClass O) ∧
      Sec5StepCorrectedAtlas P a p previous (ft3FillOpticalClass O) ∧
      Sec5StepBeforeConstantCore previous (ft3FillOpticalClass O) ∧
      Sec5StepConstantCorrectionCore a p (ft3FillOpticalClass O)) ∧
  -- (7) Trial-curvature fill reduction (`ft3_trialCurvature_of_readout`)
  (FT3TrialSchoutenSupply → ∀ {N : ℕ}
    {previous : GenerationStage N} {O : Sec5StepOutput N},
    Sec5StepTrialReadout previous O →
    Sec5StepTrialCurvatureCore (ft3FillTrialCurvature O))

end ProjectiveTwistorEinsteinGerms.Cards

end
