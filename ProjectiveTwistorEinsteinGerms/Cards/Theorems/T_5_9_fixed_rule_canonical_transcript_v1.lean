module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Fixed-Rule Canonical-Readout V3 §5 Transcript & Tube-Shrink Preservation (`T_5_9_fixed_rule_canonical_transcript_v1`)

Pure statement card (zero `T_*`/`C_*`/`S_*` imports).
Stage 1 bridge (strictly `W`-free, zero `B1..B5c`/`C2..C5`) connecting Clause (3) [existence] and
Clause (4) [Block I-D finite-prefix determination] of Proposition 5.9 while resolving Audit
Finding #4 (`HasFamilyUniformSec5TranscriptV3` hoisting `∃ U` outside `∀ N`):

1. **Fixed-rule V3 canonical readout transcript**: delivers one fixed `IsP59RepairPresentation P`
   such that for every `k : ℕ` and every `IsGenerationInput a`, there exist `E` and one
   `N`-independent precompact open `U ⊇ a.retained` satisfying the full conclusion of
   `T_5_9_canonical_readout_transcript_v1` (`C1b`) together with
   `HasFamilyUniformSec5TranscriptV3 P a U E` and `HasFixedRuleSec5Transcript P a E`.
2. **Monotone tube-shrinking preservation**: `p59ShrinkTranscriptTubes E δ R` (for any monotone
   nonincreasing positive tube sequence `0 < δ N, 1 < R N`) preserves both
   `HasFamilyUniformSec5TranscriptV3 P a U E` and `HasFixedRuleSec5Transcript P a E` while leaving
   `E.readout` identically unchanged.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

def T_5_9_fixed_rule_canonical_transcript_v1 : Prop :=
  -- Clause (1): Fixed-rule V3 canonical readout transcript (exact C1b + V3 + HasFixedRuleSec5Transcript)
  (∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        HasFamilyUniformSec5TranscriptV3 P a U E ∧
        HasFixedRuleSec5Transcript P a E ∧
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
  -- Clause (2): Monotone stage tube shrinking preserves V3 and HasFixedRuleSec5Transcript
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (U : Set (GenerationParam k)) (E : Sec5ExecutionTranscript k) (δ R : ℕ → ℝ),
    HasFamilyUniformSec5TranscriptV3 P a U E →
    HasFixedRuleSec5Transcript P a E →
    (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) →
    let E' := p59ShrinkTranscriptTubes E δ R
    HasFamilyUniformSec5TranscriptV3 P a U E' ∧
    HasFixedRuleSec5Transcript P a E' ∧
    E'.readout = E.readout ∧
    (∀ N p i, (E'.stage N p).chart i ⊆ k5Tube (δ N) (R N)) ∧
    (∀ N p i j, (E'.stage N p).overlap i j ⊆ supplementTubeOverlap (δ N) (R N) i j))

end ProjectiveTwistorEinsteinGerms.Cards

end
