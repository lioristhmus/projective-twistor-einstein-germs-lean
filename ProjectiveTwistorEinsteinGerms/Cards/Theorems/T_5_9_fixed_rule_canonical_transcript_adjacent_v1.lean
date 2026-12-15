module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Fixed-Rule Canonical-Readout V3 §5 Transcript with Non-Circular Theorem 5.5 (`T_5_9_fixed_rule_canonical_transcript_adjacent_v1`)

Pure statement card (zero `T_*`/`C_*`/`S_*` imports).
Upgrades `T_5_9_fixed_rule_canonical_transcript_v1` by connecting Theorem 5.5 non-circularly to EVERY
actual execution stage `(E.trial N p, E.trialReadout N p)` and `E.stage (N + 1) p` across all
`p ∈ a.base` and all `N : ℕ` (`HasNonCircularSec5TrialStages P a E`), while preserving this
connection under monotone tube shrinking `p59ShrinkTranscriptTubes E δ R` so that the EXACT SAME
`(P, a, E, F)` tuple used by `T_6_3_finite_six_component_section_v1` and Theorem 6.3 carries
`HasNonCircularSec5TrialStages P a E`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

def T_5_9_fixed_rule_canonical_transcript_adjacent_v1 : Prop :=
  -- Clause (1): Fixed-rule V3 canonical readout transcript + non-circular Theorem 5.5 on ALL stages
  (∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        HasFamilyUniformSec5TranscriptV3 P a U E ∧
        HasFixedRuleSec5Transcript P a E ∧
        HasNonCircularSec5TrialStages P a E ∧
        (∀ p ∈ U, ∀ N : ℕ,
          (∀ x ∈ Metric.ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
            ∀ q ∈ Metric.ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
              restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) ∧
          ∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) ∧
        ∀ N : ℕ, ∃ (δ R rPt rDir η ρ₀ : ℝ),
          0 < ρ₀ ∧
          IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p)) ∧
          ∀ p ∈ U,
            FT14LightStageChartFit (E.stage N p) rPt rDir ρ₀ ∧
            (∀ i, ∀ w ∈ k5Tube δ R,
              Metric.ball (0 : ℂ) ρ₀ ⊆ (E.readout N p).rayDomain i w ∧
              ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧
              ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt ∧
              (∀ t ∈ Metric.ball (0 : ℂ) ρ₀,
                (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
                  (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
                (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
                (E.readout N p).lift.rayDir 0 i w t = (w 2, w 4) ∧
                (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
                  (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
                jetTrunc N (fun ε =>
                  metricPair ((E.readout N p).lift.auxMetric ε
                      ((E.readout N p).lift.rayPoint ε i w t))
                    (deriv ((E.readout N p).lift.rayPoint ε i w) t)
                    (deriv ((E.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
                ∀ m : Index, jetTrunc N (fun ε =>
                  deriv (fun s => deriv ((E.readout N p).lift.rayPoint ε i w) s m) t +
                    christoffelAction ((E.readout N p).lift.auxMetric ε)
                      ((E.readout N p).lift.rayPoint ε i w t)
                      (deriv ((E.readout N p).lift.rayPoint ε i w) t)
                      (deriv ((E.readout N p).lift.rayPoint ε i w) t) m) = 0) ∧
              ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
                IsOpticalFundamentalOn (Metric.ball (0 : ℂ) ρ₀)
                  (ft14LightStageOptPot (E.readout N p).lift q.1 i q.2)
                  (fun t => (E.readout N p).lift.fundamental q.1 i t q.2)) ∧
            ∀ i j, ∀ z ∈ (E.stage N p).overlap i j,
              (E.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z) ∧
  -- Clause (2): Monotone stage tube shrinking preserves V3, HasFixedRuleSec5Transcript, and HasNonCircularSec5TrialStages
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (U : Set (GenerationParam k)) (E : Sec5ExecutionTranscript k) (δ R : ℕ → ℝ),
    HasFamilyUniformSec5TranscriptV3 P a U E →
    HasFixedRuleSec5Transcript P a E →
    HasNonCircularSec5TrialStages P a E →
    (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) →
    let E' := p59ShrinkTranscriptTubes E δ R
    HasFamilyUniformSec5TranscriptV3 P a U E' ∧
    HasFixedRuleSec5Transcript P a E' ∧
    HasNonCircularSec5TrialStages P a E' ∧
    E'.readout = E.readout ∧
    (∀ N p i, (E'.stage N p).chart i ⊆ k5Tube (δ N) (R N)) ∧
    (∀ N p i j, (E'.stage N p).overlap i j ⊆ supplementTubeOverlap (δ N) (R N) i j))

end ProjectiveTwistorEinsteinGerms.Cards

end
