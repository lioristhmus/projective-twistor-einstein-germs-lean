module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Block I-C Card C1b: Canonical-Readout Family-Uniform §5 Transcript (`T_5_9_canonical_readout_transcript_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Upgrades the family-uniform V2 strict §5 transcript from Block I-A (`T_5_9_family_uniform_transcript_v1`)
so that every stage `N` on the fixed precompact open neighborhood `U ⊇ a.retained` carries
explicit canonical readout geometry with `p`-uniform `(δ, R, rPt, rDir, η, ρ₀)`:
* `FT14LightStageChartFit (E.stage N p) rPt rDir ρ₀`;
* `ball (0 : ℂ) ρ₀ ⊆ (E.readout N p).rayDomain i w` on every tube point `w ∈ k5Tube δ R`;
* joint `(ε, w, t)` analyticity of `rayPoint` and `fundamental`, uniform-in-`(ε, w)` optical
  fundamental matrix ODE on `ball 0 ρ₀`, flat-limit ray and hit-time formulas
  `rayPoint 0 i w t = ft2RayPoint i w t`, `rayDir 0 i w t = (w 2, w 4)`, and
  `hitTime 0 i j z = ft2HitTime i j z`;
* modulo-`ε^(N+1)` auxiliary-metric null-geodesic equations for `rayPoint ε i w t` on `ball 0 ρ₀`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- Family-uniform V2 strict §5 execution transcript equipped with explicit canonical readout
joint `(ε, w, t)` analyticity of `rayPoint` and `fundamental`, uniform optical fundamental ODE,
flat-limit ray/hit formulas, and modulo-`ε^(N+1)` auxiliary null-geodesic equations on a
`p`-uniform ray ball `ball 0 ρ₀` (Block I-C Card C1b). -/
def T_5_9_canonical_readout_transcript_v1 : Prop :=
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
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
