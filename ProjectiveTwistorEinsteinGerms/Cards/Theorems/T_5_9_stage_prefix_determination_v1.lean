module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Core Card D3: Raw Stage Finite-Prefix Determination

Pure statement card (zero `T_*` / `C_*` imports) for Block I-D Deliverable D3 (Proposition 5.9,
manuscript L1159–1170): for any presentation `P` satisfying `IsP59RepairPresentation P` and any
`(N, d : ℕ)`, there exists a uniform finite input-prefix order `R : ℕ` (depending only on `N, d`)
such that any two fixed-trial-rule §5 execution transcripts `E₁, E₂` whose original inputs
`a₁, a₂` agree on `(generationPlus, generationMinus)` up to order `R` produce raw stages
`E₁.stage N 0` and `E₂.stage N 0` agreeing to transverse jet order `(N, d)` (`StageTransverseJetEqV2`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Topology BigOperators

/-- Block I-D Card D3: finite-prefix determination of the corrected raw stage `E.stage N 0` up to
transverse jet order `(N, d)` (`StageTransverseJetEqV2`), for any `IsP59RepairPresentation P`
and any two `HasFixedRuleSec5Transcript` transcripts. -/
def T_5_9_stage_prefix_determination_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ (N d : ℕ), ∃ R : ℕ,
      ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
        IsOriginalInput a₁ → IsOriginalInput a₂ →
        (∀ r ≤ R, generationPlus a₁ r = generationPlus a₂ r ∧
          generationMinus a₁ r = generationMinus a₂ r) →
        ∀ (E₁ E₂ : Sec5ExecutionTranscript 0),
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₁) E₁ →
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₂) E₂ →
          StageTransverseJetEqV2 N d (E₁.stage N 0) (E₂.stage N 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
