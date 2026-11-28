module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

/-!
# Fixed-Rule Family-Uniform §5 Execution Transcript with Non-Circular Theorem 5.5 (`T_5_9_fixed_rule_uniform_transcript_v2`)

Pure statement card (zero `T_*`/`C_*`/`S_*` imports).
Upgrades `T_5_9_fixed_rule_uniform_transcript_v1` by additionally certifying on the `N`-independent
precompact open neighborhood `U ⊇ a.retained` that every actual trial stage and readout
`(E.trial N p, E.trialReadout N p)` satisfies `HasNonCircularSec5TrialStageAt P a E N p`:
it meets all nine applicability hypotheses of Theorem 5.5 (`T_5_5_actual_defect_to_schouten_class_v1`),
has `HasNonCircularTrialOpticalClass`, identifies `E_iso([r_m]) = (E.stage (N + 1) p).opticalClass m`
with `d5SymbolD m = 0`, and feeds `E_iso([r_m])` directly into the step-`N` correction `HasSum`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

def T_5_9_fixed_rule_uniform_transcript_v2 : Prop :=
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        (∀ N : ℕ, ∃ (δ R rPt rDir η : ℝ),
          IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p))) ∧
        (∀ p ∈ U,
          (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
            (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
          ∀ N : ℕ,
            (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
              (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
                residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
              ∀ a₁ b₁ : Bool,
                (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                  algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
            (∀ i j,
              (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
                ((E.stage (N + 1) p).overlap i j)) ∧
              ∀ z ∈ (E.stage (N + 1) p).overlap i j,
                (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z)) ∧
        ∀ p ∈ U, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p

end ProjectiveTwistorEinsteinGerms.Cards

end
