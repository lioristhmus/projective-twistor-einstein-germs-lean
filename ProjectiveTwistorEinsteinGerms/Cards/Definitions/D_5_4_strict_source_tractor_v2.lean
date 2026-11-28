module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v1

/-!
# Strict Source Contact Multiplier and Canonical Standard Tractor Predicates (Section 5, v2)

Versioned refinement of `D_5_4_strict_source_tractor_v1` closing all audit findings on M1 and M2
without modifying any existing registered card or definition:

* `IsStrictSourceContactMultiplierV2`: strengthens `IsStrictSourceContactMultiplier` with
  `C.overlap i j ⊆ k5Overlap i j` and `φ 0 i j z = k5Transition i j z` on every overlap.
* `IsSourceRayTractorTransportV2`: strengthens `IsSourceRayTractorTransport` with openness,
  preconnectedness, `0 ∈ R.rayDomain i z`, and ray-ball inclusion
  `∀ t ∈ R.rayDomain i z, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) R.pointRadius`.
* `IsStrictSourceSelectedTractorV2`: strengthens `IsStrictSourceSelectedTractor` with ray-ball
  inclusion on every `z ∈ readoutRayEvalBase C i` and `t ∈ R.rayDomain i z`.
* `IsStrictSourceAffineOverlapV2`: strengthens `IsStrictSourceAffineOverlap` by hoisting the
  parallel-transport witness `∃ U` outside `j` (one `U` per chart point `(i, z)` satisfying
  `IsSourceRayTractorTransportV2` and matching `G_{ij}` modulo `ε^(N+1)` on every overlap `j`).
* `IsStrictCorrectedSourceStageV2`, `HasStrictSec5ExecutionTranscriptV2`,
  `FNCTranscriptSupplyStrictAV2`: V2 strict transcript predicates, additionally binding
  `(E.beforeConstant N p).chart` and `.overlap` to `(E.stage (N + 1) p).chart` and `.overlap`.

Pure definitions only; zero proof terms.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- V2 strict contact multiplier: `IsStrictSourceContactMultiplier` together with overlap inclusion
in `k5Overlap` and flat-limit agreement `φ 0 i j z = k5Transition i j z`. -/
def IsStrictSourceContactMultiplierV2 {N : ℕ} (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  IsStrictSourceContactMultiplier C R ∧
  (∀ i j, C.overlap i j ⊆ k5Overlap i j) ∧
  ∀ i j, ∀ z ∈ C.overlap i j,
    (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      k5Transition i j z

/-- V2 ray tractor parallel transport: `IsSourceRayTractorTransport` together with openness,
preconnectedness, `0 ∈ R.rayDomain i z`, and ray-ball inclusion inside `Metric.ball 0 R.pointRadius`. -/
def IsSourceRayTractorTransportV2 (Λ : ℂ) (R : SourceStageReadout) (i : K5Chart) (z : P9Pt)
    (U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  IsOpen (R.rayDomain i z) ∧ IsPreconnected (R.rayDomain i z) ∧ (0 : ℂ) ∈ R.rayDomain i z ∧
  (∀ t ∈ R.rayDomain i z, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) R.pointRadius) ∧
  IsSourceRayTractorTransport Λ R i z U

/-- V2 strict selected tractor: `IsStrictSourceSelectedTractor` together with ray-ball inclusion
for every `z ∈ readoutRayEvalBase C i` and `t ∈ R.rayDomain i z`. -/
def IsStrictSourceSelectedTractorV2 {N : ℕ} (Λ : ℂ) (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  IsStrictSourceSelectedTractor Λ C R ∧
  ∀ i, ∀ z ∈ readoutRayEvalBase C i, ∀ t ∈ R.rayDomain i z,
    R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) R.pointRadius

/-- V2 strict affine overlap: `IsStrictSourceAffineOverlap` together with a single `j`-independent
`IsSourceRayTractorTransportV2` witness `U` at each chart point `(i, z)` matching every overlap
transition `G_{ij}` at landing time `R.lift.hitTime ε i j z` modulo `ε^(N+1)`. -/
def IsStrictSourceAffineOverlapV2 {N : ℕ} (Λ : ℂ) (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  IsStrictSourceAffineOverlap Λ C R ∧
  ∀ i, ∀ z ∈ C.chart i,
    ∃ U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      IsSourceRayTractorTransportV2 Λ R i z U ∧
      ∀ j, z ∈ C.overlap i j → ∀ a b : Fin 6,
        jetTrunc N (fun ε => (match R.lift.raw ε with
          | (_, _, _, _, _, _, G, _, _, _, _) => G i j z) a b) =
          jetTrunc N (fun ε => U ε (R.lift.hitTime ε i j z) a b)

/-- V2 strict corrected source stage. -/
def IsStrictCorrectedSourceStageV2 {N : ℕ} (Λ : ℂ) (a : OriginalInputRep)
    (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  IsCorrectedSourceStage Λ a C R ∧
  IsStrictSourceContactMultiplierV2 C R ∧
  IsStrictSourceSelectedTractorV2 Λ C R ∧
  IsStrictSourceAffineOverlapV2 Λ C R

/-- V2 strict §5 execution transcript, additionally binding `beforeConstant.chart` and
`beforeConstant.overlap` to the corresponding `N + 1` stage domains. -/
def HasStrictSec5ExecutionTranscriptV2 {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k) : Prop :=
  HasSec5ExecutionTranscript P a E ∧
  ∀ p ∈ a.base, ∀ N : ℕ,
    IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E.stage N p) (E.readout N p) ∧
    IsStrictSourceContactMultiplierV2 (E.beforeConstant N p) (E.beforeConstantReadout N p) ∧
    (∀ i, (E.beforeConstant N p).chart i = (E.stage (N + 1) p).chart i) ∧
    (∀ i j, (E.beforeConstant N p).overlap i j = (E.stage (N + 1) p).overlap i j)

/-- V2 strict version of `FNCTranscriptSupplyA`. -/
def FNCTranscriptSupplyStrictAV2 : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ E : Sec5ExecutionTranscript k,
        HasStrictSec5ExecutionTranscriptV2 P a E ∧
        HasAnalyticSec5Readouts a E ∧
        HasMarkedReadoutMetrics a E

end ProjectiveTwistorEinsteinGerms.Cards

end
