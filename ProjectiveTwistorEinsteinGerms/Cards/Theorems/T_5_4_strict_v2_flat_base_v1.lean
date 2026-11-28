module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# V2 Strict-to-Legacy Forgetful Lemmas and Bounded Flat Base Stage (Section 5, v1)

Standard lemma statement card bundling:
1–6. Forgetful implications `V2 → V1 → legacy` for corrected source stages, execution transcripts,
     and transcript supplies (`FNCTranscriptSupplyStrictAV2 → FNCTranscriptSupplyStrictA → FNCTranscriptSupplyA`);
7. Arbitrary-order flat non-vacuity of the V2 strict M1 and M2 predicates for any `(N, Λ)`;
8. Existence of a bounded flat base stage `(C₀, R₀)` at `N = 0` satisfying `IsSec5BaseStage`,
   `IsStrictCorrectedSourceStageV2`, `IsAnalyticSourceReadout`, `IsSec5ReadoutMarked 0`, and
   the 0th-order flat limits and 4-point normalization needed to seed the §5 induction.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

def T_5_4_strict_v2_flat_base_v1 : Prop :=
  -- (1) V2 → V1 corrected source stage
  (∀ {N : ℕ} {Λ : ℂ} {a : OriginalInputRep} {C : GenerationStage N} {R : SourceStageReadout},
    IsStrictCorrectedSourceStageV2 Λ a C R → IsStrictCorrectedSourceStage Λ a C R) ∧
  -- (2) V1 → legacy corrected source stage
  (∀ {N : ℕ} {Λ : ℂ} {a : OriginalInputRep} {C : GenerationStage N} {R : SourceStageReadout},
    IsStrictCorrectedSourceStage Λ a C R → IsCorrectedSourceStage Λ a C R) ∧
  -- (3) V2 → V1 execution transcript
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasStrictSec5ExecutionTranscriptV2 P a E → HasStrictSec5ExecutionTranscript P a E) ∧
  -- (4) V1 → legacy execution transcript
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasStrictSec5ExecutionTranscript P a E → HasSec5ExecutionTranscript P a E) ∧
  -- (5) V2 → V1 transcript supply
  (FNCTranscriptSupplyStrictAV2 → FNCTranscriptSupplyStrictA) ∧
  -- (6) V1 → legacy transcript supply
  (FNCTranscriptSupplyStrictA → FNCTranscriptSupplyA) ∧
  -- (7) Arbitrary-order V2 flat non-vacuity for M1 and M2
  (∀ (N : ℕ) (Λ : ℂ),
    ∃ (C : GenerationStage N) (R : SourceStageReadout),
      IsStrictSourceContactMultiplierV2 C R ∧
      IsStrictSourceSelectedTractorV2 Λ C R ∧
      IsStrictSourceAffineOverlapV2 Λ C R) ∧
  -- (8) Bounded flat base stage at N = 0 seeding the V2 §5 execution induction
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k),
    ∃ (C₀ : GenerationStage 0) (R₀ : SourceStageReadout),
      IsSec5BaseStage P a p C₀ R₀ ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) C₀ R₀ ∧
      IsAnalyticSourceReadout C₀ R₀ ∧
      IsSec5ReadoutMarked 0 R₀ ∧
      (∀ i j, ∀ z ∈ C₀.overlap i j,
        (fun q => residue 0 (C₀.point i j z q)) = k5Transition i j z) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), residue 0 (C₀.density x) = 1) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
        residue 0 (C₀.graph i x q) = ft2FlatScalar i x q) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
        C₀.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])))

end ProjectiveTwistorEinsteinGerms.Cards

end
