module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1

/-!
# Successor predicates with an amplitude-analytic §5 transcript

Copies of `FNCTranscriptSupply` (`D_6_2_finite_side_interfaces_v1`), `LaunchFiniteSourceConstruction`
and `LaunchGeneratedFamilyConclusion` (`D_6_2_normalization_successor_v10`), each with the single
added conjunct `HasAnalyticSec5Readouts a E` (`D_2_4_transcript_analyticity_v1`) right after
`HasSec5ExecutionTranscript P a E`. All other conjuncts are copied unchanged, so each new predicate
implies the old one by dropping that conjunct. The comparison predicate
`LaunchNormalizedJetComparison` quantifies over every transcript with `HasSec5ExecutionTranscript`
and is used unchanged. Manuscript: L727, L852, L1084 (see `D_2_4_transcript_analyticity_v1`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- `FNCTranscriptSupply` with analytic readouts. -/
def FNCTranscriptSupplyA : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ E : Sec5ExecutionTranscript k, HasSec5ExecutionTranscript P a E ∧
        HasAnalyticSec5Readouts a E ∧ HasMarkedReadoutMetrics a E

/-- `LaunchFiniteSourceConstruction` with analytic readouts. -/
def LaunchFiniteSourceConstructionA : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasSec5ExecutionTranscript P a E ∧ HasAnalyticSec5Readouts a E ∧
          IsLaunchFiniteSourceNormalization P a E F

/-- `LaunchGeneratedFamilyConclusion` with analytic readouts. -/
def LaunchGeneratedFamilyConclusionA {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) : Prop :=
  ∃ (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)),
    HasSec5ExecutionTranscript P a E ∧ HasAnalyticSec5Readouts a E ∧
    IsCartanGenerationWitness P a W ∧
    IsLaunchFiniteSourceNormalization P a E F ∧ IsLaunchAnalyticNormalization P a W B ∧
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
