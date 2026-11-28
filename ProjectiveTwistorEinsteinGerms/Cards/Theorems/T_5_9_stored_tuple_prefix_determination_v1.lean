module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Core Card D4: Normalized Stored Tuple Finite-Prefix Determination

Pure statement card (zero `T_*` / `C_*` imports) for Block I-D Deliverable D4 (Proposition 5.9,
manuscript L1159 & L1172): for any presentation `P` satisfying `IsP59RepairPresentation P` and
any `(N, d : ℕ)`, there exists a uniform finite input-prefix order `R : ℕ` (depending only on
`N, d`) such that any two fixed-trial-rule §5 execution transcripts `E₁, E₂` and full finite-side
normalizations `F₁, F₂` (`IsFullFiniteSourceNormalizationV2`, taken as a hypothesis, completely
independent of Block I-C) whose original inputs `a₁, a₂` agree on `(generationPlus,
generationMinus)` up to order `R` satisfy both `StageTransverseJetEqV2 N d (E₁.stage N 0)
(E₂.stage N 0)` and `StoredTupleTransverseJetEqV2 N d (F₁.X N 0) (F₂.X N 0)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Topology BigOperators

/-- Block I-D Card D4: finite-prefix determination of both the corrected raw stage `E.stage N 0`
(`StageTransverseJetEqV2`) and the normalized stored tuple `F.X N 0`
(`StoredTupleTransverseJetEqV2`), taking `IsFullFiniteSourceNormalizationV2` as a hypothesis
(zero Cartan `W` or Block I-C proof dependencies). -/
def T_5_9_stored_tuple_prefix_determination_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ (N d : ℕ), ∃ R : ℕ,
      ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
        IsOriginalInput a₁ → IsOriginalInput a₂ →
        (∀ r ≤ R, generationPlus a₁ r = generationPlus a₂ r ∧
          generationMinus a₁ r = generationMinus a₂ r) →
        ∀ (E₁ E₂ : Sec5ExecutionTranscript 0),
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₁) E₁ →
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₂) E₂ →
        ∀ (F₁ F₂ : FiniteGenerationNormalization 0),
          IsFullFiniteSourceNormalizationV2 P (singleGenerationInput Λ a₁) E₁ F₁ →
          IsFullFiniteSourceNormalizationV2 P (singleGenerationInput Λ a₂) E₂ F₂ →
          StageTransverseJetEqV2 N d (E₁.stage N 0) (E₂.stage N 0) ∧
          StoredTupleTransverseJetEqV2 N d (F₁.X N 0) (F₂.X N 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
