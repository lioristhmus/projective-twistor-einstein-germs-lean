module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Hoisted Family-Uniform V3 §5 Transcript Definition (`D_5_9_fixed_rule_uniform_defs_v1`)

Pure definition card (zero proof terms, zero `T_*`/`C_*`/`S_*` imports) resolving Audit Finding #4
on top of `D_5_9_prefix_defs_v1`:

* `HasFamilyUniformSec5TranscriptV3`: hoists ONE `N`-independent precompact open neighborhood
  `U ⊇ a.retained` (`IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U)`)
  outside `∀ N`, unifies a single analytic radius `η > 0` across all 16 entries of `rawMetric` and
  `density` at every stage `N`, and includes `HasFamilyUniformSec5TranscriptV2 P a E` so that
  `HasFamilyUniformSec5TranscriptV3 P a F.nearby E` aligns `U = F.nearby` directly.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

/-- Hoisted `N`-independent precompact family-uniform V3 §5 execution transcript (resolving Audit
Finding #4): fixes one precompact open neighborhood `U` of `a.retained` inside `a.base` outside
`∀ N`, unifies a single analytic radius `η > 0` across all 16 entries of `rawMetric` and `density`
at every stage `N`, and includes `HasFamilyUniformSec5TranscriptV2 P a E`. -/
def HasFamilyUniformSec5TranscriptV3 {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (U : Set (GenerationParam k))
    (E : Sec5ExecutionTranscript k) : Prop :=
  IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
  HasFamilyUniformSec5TranscriptV2 P a E ∧
  ∀ N : ℕ, ∃ (rPt rDir δTube RTube η : ℝ),
    0 < rPt ∧ 1 < rDir ∧ 0 < δTube ∧ 1 < RTube ∧ 0 < η ∧
    (∀ p ∈ U,
      rPt ≤ (E.readout N p).pointRadius ∧
      rDir ≤ (E.readout N p).directionRadius ∧
      ∀ i, k5Tube δTube RTube ⊆ (E.stage N p).chart i) ∧
    (∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt =>
          (E.readout N v.1).lift.rawMetric v.2.1 v.2.2 a₁ b₁)
        (U ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt))) ∧
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt =>
        (E.readout N v.1).lift.density v.2.1 v.2.2)
      (U ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt))

end ProjectiveTwistorEinsteinGerms.Cards

end
