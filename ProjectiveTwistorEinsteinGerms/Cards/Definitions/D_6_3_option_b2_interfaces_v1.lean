module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

/-!
# Theorem 6.3 Option B-2 Interfaces (`D_6_3_option_b2_interfaces_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) supporting the
Theorem 6.3 Option B-2 milestone (`T_6_3_coefficient_comparison_convergence_v2`):

* `HasFamilyUniformSec5TranscriptOn`: strengthens `HasFamilyUniformSec5TranscriptV2` by hoisting a
  **single `N`-independent precompact open neighborhood `U`** (`IsOpen U ∧ a.retained ⊆ U ∧
  closure U ⊆ a.base ∧ IsCompact (closure U)`) outside `∀ N : ℕ`, with **one unified amplitude
  radius `η > 0`** across all 16 entries of `rawMetric` and `density` at every stage `N` (resolving
  Part I Audit Finding #4 / Checkpoint 3 Note (a)).
* `HasCanonicalReadoutTranscriptOn`: pure interface predicate packaging the per-`(E, U)` canonical
  readout contract delivered by registered `T_5_9_canonical_readout_transcript_v1` (Card C1b),
  allowing the `W`-free finite-side Option B-2 assembly (`T_6_3_wfree_finite_norm_from_readout_v1`)
  to run strictly inside Stage 1 (`≤ 1,600` transitive closed modules).

Manuscript: `source/paper-v1.0/manuscript.md`, §5.9 (L1155–1175), §6.1–6.3 (L1185–1309).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- Hoisted family-uniform V2 strict §5 execution transcript on a single `N`-independent
precompact open neighborhood `U` of `a.retained` inside `a.base`, with one unified amplitude
radius `η > 0` across all 16 entries of `rawMetric` and `density` at every stage `N`
(resolving Part I Audit Finding #4 / Checkpoint 3 Note (a)). -/
def HasFamilyUniformSec5TranscriptOn {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (U : Set (GenerationParam k))
    (E : Sec5ExecutionTranscript k) : Prop :=
  HasFamilyUniformSec5TranscriptV2 P a E ∧
  IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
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

/-- Pure interface predicate capturing the per-`(E, U)` canonical-readout family-uniform §5
transcript contract supplied by `T_5_9_canonical_readout_transcript_v1` (Block I-C Card C1b). -/
def HasCanonicalReadoutTranscriptOn {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (U : Set (GenerationParam k))
    (E : Sec5ExecutionTranscript k) : Prop :=
  IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
  HasFamilyUniformSec5TranscriptV2 P a E ∧
  HasSec5TranscriptSupplementCore P a E ∧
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
        (E.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z

end ProjectiveTwistorEinsteinGerms.Cards

end
