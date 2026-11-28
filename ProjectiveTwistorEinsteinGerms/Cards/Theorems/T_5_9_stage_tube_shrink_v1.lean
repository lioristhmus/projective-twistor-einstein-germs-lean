module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Block I-C Card C1: Monotone Stage Tube Shrinking (`T_5_9_stage_tube_shrink_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Shows that intersecting every stage `N`'s chart and overlap domains (and matching
`beforeConstant N`) of a V2 strict family-uniform §5 execution transcript `E` with a monotone
nonincreasing sequence of open tubes `k5Tube (δ N) (R N)` and `supplementTubeOverlap (δ N) (R N)`
preserves `HasFamilyUniformSec5TranscriptV2 P a E'` and `HasSec5TranscriptSupplementCore P a E'`
while leaving `E.readout` identically unchanged.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- Monotone stage tube shrinking preserving `HasFamilyUniformSec5TranscriptV2`,
`HasSec5TranscriptSupplementCore`, and `E.readout` identically (Block I-C Card C1). -/
def T_5_9_stage_tube_shrink_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (δ R : ℕ → ℝ),
    HasFamilyUniformSec5TranscriptV2 P a E →
    HasSec5TranscriptSupplementCore P a E →
    (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) →
    let E' := p59ShrinkTranscriptTubes E δ R
    HasFamilyUniformSec5TranscriptV2 P a E' ∧
    HasSec5TranscriptSupplementCore P a E' ∧
    E'.readout = E.readout ∧
    (∀ N p i, (E'.stage N p).chart i ⊆ k5Tube (δ N) (R N)) ∧
    (∀ N p i j, (E'.stage N p).overlap i j ⊆ supplementTubeOverlap (δ N) (R N) i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
