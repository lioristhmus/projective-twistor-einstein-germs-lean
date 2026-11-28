module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2

/-!
# Strict V2 Re-wiring Interfaces (Plan 6.3-2 Part A)

Pure definition card (zero proof terms) providing strict V2 counterparts of
`LaunchFiniteSourceConstructionA` and `LaunchGeneratedFamilyConclusionA`
(`D_6_2_launch_analytic_transcript_v1`), replacing `HasSec5ExecutionTranscript P a E` with
`HasStrictSec5ExecutionTranscriptV2 P a E` (closing M1 & M2) and retaining
`HasMarkedReadoutMetrics a E` alongside `HasAnalyticSec5Readouts a E` and
`IsLaunchFiniteSourceNormalization P a E F`.

Manuscript: `source/paper-v1.0/manuscript.md`, §2.4 Theorem 2.4 (L223), §5.4–5.7,
§6.2 (L1226–1276), §6.3 Theorem 6.3 (L1281–1308).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Strict V2 counterpart of `LaunchFiniteSourceConstructionA`: explicitly exposes
`HasStrictSec5ExecutionTranscriptV2 P a E` (closing M1 & M2) and retains
`HasMarkedReadoutMetrics a E` alongside `HasAnalyticSec5Readouts a E` and
`IsLaunchFiniteSourceNormalization P a E F`. -/
def LaunchFiniteSourceConstructionStrictV2 : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasStrictSec5ExecutionTranscriptV2 P a E ∧
        HasAnalyticSec5Readouts a E ∧
        HasMarkedReadoutMetrics a E ∧
        IsLaunchFiniteSourceNormalization P a E F

/-- Strict V2 counterpart of `LaunchGeneratedFamilyConclusionA` (Theorem 2.4 L223 core):
explicitly exposes `HasStrictSec5ExecutionTranscriptV2 P a E` (closing M1 & M2) and
`HasMarkedReadoutMetrics a E` on the single existential witness `(E, W, F, B, X)`. -/
def LaunchGeneratedFamilyConclusionStrictV2 {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) : Prop :=
  ∃ (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)),
    HasStrictSec5ExecutionTranscriptV2 P a E ∧
    HasAnalyticSec5Readouts a E ∧
    HasMarkedReadoutMetrics a E ∧
    IsCartanGenerationWitness P a W ∧
    IsLaunchFiniteSourceNormalization P a E F ∧
    IsLaunchAnalyticNormalization P a W B ∧
    IsOpen (storedJetComparisonBase F B) ∧ a.retained ⊆ storedJetComparisonBase F B ∧
    IsStoredJetExtension F B X ∧
    (∀ n m (h : n ≤ m) p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ B.D.core s →
      truncate h (X m p s x) = X n p s x) ∧
    (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc → ∀ p ∈ a.retained, ∀ s x, x ∈ B.D.core s →
      HasSum (ampTaylorCoeff (fun ε => B.Y p ε s x)) (B.Y p 1 s x) ∧
      ∀ N : ℕ, ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
        B.bound * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
    ∀ p ∈ storedJetComparisonBase F B,
      IsRayObjectT (a.label p) (B.ray p 1) ∧
      IsRayComparisonT (B.ray p 1) (W.ray p 1) (B.comparison p 1) ∧
      (RayHom.base (B.comparison p 1)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p 1) true ∧
      ∃ g : MetricField, RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
        FixedMarkIsometric g (W.metric p 1) ∧
        germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
        germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
        (∃ δ ρ : ℝ, IsOriginalInput (germInput (a.label p) g δ ρ) ∧
          OriginalInputEquiv (germInput (a.label p) g δ ρ) (a.input p)) ∧
        ∀ g' : MetricField, IsMarkedEinsteinGerm (a.label p) g' →
          germPlusRecord (a.label p) g' = generationPlus (a.input p) →
          germMinusRecord (a.label p) g' = generationMinus (a.input p) →
          FixedMarkIsometric g g'

end ProjectiveTwistorEinsteinGerms.Cards

end
