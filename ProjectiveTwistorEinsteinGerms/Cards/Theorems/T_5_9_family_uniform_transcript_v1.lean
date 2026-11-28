module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Block I-A Card A8: Family-Uniform V2 Strict §5 Execution Transcript (`HasFamilyUniformSec5TranscriptV2`, Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Discharges Block I-A (M4 / audit A-6 resolution) completely without Cartan witness `W` or nonlinear
Einstein solvers: constructs ONE fixed `IsP59RepairPresentation` `P` such that for every
`k : ℕ` and every `IsGenerationInput a`, there exist a §5 execution transcript `E` and ONE
`N`-independent precompact open neighborhood `U` of `a.retained` inside `a.base` satisfying:
* `HasFamilyUniformSec5TranscriptV2 P a E` (V2 strict execution transcript, analytic readouts,
  marked readout metrics, and stage-wise local `p`-uniform tubes / readouts / joint `(p, ε, x)`-
  analytic `rawMetric` and `density`);
* `HasSec5TranscriptSupplementCore P a E`;
* stage-wise `IsFamilyUniformStageData` on the fixed `N`-independent `U` for every `N : ℕ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

def T_5_9_family_uniform_transcript_v1 : Prop :=
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        ∀ N : ℕ, ∃ (δ R rPt rDir η : ℝ),
          IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p))

end ProjectiveTwistorEinsteinGerms.Cards

end
