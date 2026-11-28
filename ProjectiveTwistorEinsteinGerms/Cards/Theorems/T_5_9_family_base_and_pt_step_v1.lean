module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Block I-A Card A8a: Family-Uniform V2 Flat Base Stage and Pointwise V2 Fallback Step (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Bundles the two base/exterior ingredients needed by Card A8 (`T_5_9_family_uniform_transcript_v1`):
1. The explicit `p`-uniform V2 bounded flat base stage at `N = 0` over all of `a.base`
   (constant tube `(1/16, 2)`, constant radii `(1, 2)`, constant flat metric and unit density),
   satisfying `IsFamilyUniformStageData`, `IsSec5BaseStage`, `IsFT14MoserStageInvariant`, and
   `IsStrictCorrectedSourceStageV2` simultaneously across `a.base`;
2. The pointwise single-step V2 strict §5 transition for any `IsP59RepairPresentation P` and any
   parameter `p ∈ a.base`, used outside the uniform neighborhood `V₅` when splicing into the
   global family-step induction (`sec5_transcript_exists_of_family_steps_out`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

def T_5_9_family_base_and_pt_step_v1 : Prop :=
  -- (1) Explicit `p`-uniform V2 bounded flat base stage at `N = 0` over `a.base`
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    ∃ S₀ : GenerationParam k → GenerationStage 0 × SourceStageReadout,
      IsFamilyUniformStageData P a a.base (1 / 16 : ℝ) 2 1 2 1 S₀ ∧
      ∀ p ∈ a.base,
        IsSec5BaseStage P a p (S₀ p).1 (S₀ p).2 ∧
        IsFT14MoserStageInvariant P a p (S₀ p).1 (S₀ p).2 ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S₀ p).1 (S₀ p).2) ∧
  -- (2) Pointwise V2 strict single step for any `IsP59RepairPresentation P` at `p ∈ a.base`
  (∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {C : GenerationStage N} {R : SourceStageReadout},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    p ∈ a.base →
    IsFT14MoserStageInvariant P a p C R →
    ∃ O : Sec5StepOutput N,
      IsSec5Step P a p C O ∧
      IsFT14MoserStageInvariant P a p O.next O.nextReadout ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout ∧
      IsAnalyticSourceReadout O.trial O.trialReadout ∧
      IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
      IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
      (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
      (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j))

end ProjectiveTwistorEinsteinGerms.Cards

end
