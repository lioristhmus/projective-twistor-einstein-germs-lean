module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- The raw auxiliary metric at the moving real re-hit is the same raw
Einstein metric multiplied by the squared density through order N. -/
def T_9_7_stored_aux_metric_at_rehit_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout)
    (L : FiniteSourceMetricLift),
    IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    ∀ i : K5Chart, ∀ z ∈ C.chart i,
      let τ := fun ε => L.physicalHitTime ε i z
      let X := fun ε => R.lift.rayPoint ε i z (τ ε)
      τ 0 = 0 → AnalyticAt ℂ τ 0 →
      X 0 ∈ ball (0 : MPt) R.pointRadius →
      ∀ a b : Index,
        jetTrunc N (fun ε => R.lift.auxMetric ε (X ε) a b) =
          jetTrunc N (fun ε => R.lift.density ε (X ε) ^ 2 * R.lift.rawMetric ε (X ε) a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
