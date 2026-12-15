module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The same corrected finite source tower and finite normalization retain
the adjacent graph and density restrictions on their common parameter
neighborhood, along with the actual analytic re-hit witnesses at every degree. -/
def T_9_7_actual_adjacent_finite_rehit_source_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    ∀ (E₀ : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
      HasCanonicalReadoutTranscriptOn P a U E₀ →
      HasFamilyUniformSec5TranscriptV3 P a U E₀ →
      HasFixedRuleSec5Transcript P a E₀ →
      HasNonCircularSec5TrialStages P a E₀ →
      (∀ p ∈ U, ∀ N : ℕ,
        (∀ x ∈ ball (0 : MPt) (E₀.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
          ∀ q ∈ ball (0 : K5Dir) (E₀.readout (N + 1) p).directionRadius,
            restriction N ((E₀.stage (N + 1) p).graph i x q) = (E₀.stage N p).graph i x q) ∧
        ∀ x : MPt, restriction N ((E₀.stage (N + 1) p).density x) = (E₀.stage N p).density x) →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasFamilyUniformSec5TranscriptOn P a F.nearby E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        HasFixedRuleSec5Transcript P a E ∧
        HasNonCircularSec5TrialStages P a E ∧
        IsFullFiniteSourceNormalizationV2 P a E F ∧
        (∀ p ∈ F.nearby, ∀ N : ℕ,
          (∀ x ∈ ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
            ∀ q ∈ ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
              restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) ∧
          ∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) ∧
        (∀ N p, p ∈ F.nearby →
          ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
            (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
            IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y ∧
            IsFiniteRehitCauchyPushforward (E.stage N p) L Y normalized' ∧
            (∀ i, ∀ z ∈ (E.stage N p).chart i,
              let x := ft2RayBase i z
              z ∈ (F.domain N p).chart i ∧
              x ∈ ball (0 : MPt) (F.domain N p).pointRadius ∧
              (E.readout N p).lift.rayPoint 0 i z 0 = x ∧
              L.physicalHitTime 0 i z = 0 ∧
              L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
              L.affineSlope 0 i z = generationHilbertFrameSign i ∧
              AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
              AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
              AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
              AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
              AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
              L.toNormal 0 x = x ∧
              (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
                AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
              L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false)) ∧
        ∃ (δ R : ℕ → ℝ),
          (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) ∧
          E = p59ShrinkTranscriptTubes E₀ δ R ∧
          F.nearby ⊆ U

end ProjectiveTwistorEinsteinGerms.Cards

end
