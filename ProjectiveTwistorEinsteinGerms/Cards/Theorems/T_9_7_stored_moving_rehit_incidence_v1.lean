module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- The actual corrected source evaluation at the finite lift's moving
physical hit preserves the incidence point and its spacetime covector
through order N. The ray parameter zero has an open source time parent. -/
def T_9_7_stored_moving_rehit_incidence_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout)
    (L : FiniteSourceMetricLift),
    IsFiniteContactStage C → IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    ∀ i : K5Chart, ∀ z ∈ C.chart i,
      let τ := fun ε => L.physicalHitTime ε i z
      R.rayDomain i z ∈ 𝓝 (0 : ℂ) → τ 0 = 0 → AnalyticAt ℂ τ 0 →
      let X := fun ε => R.lift.rayPoint ε i z (τ ε)
      let Q := fun ε : ℂ => ![(R.lift.rayDir ε i z (τ ε)).1, (R.lift.rayDir ε i z (τ ε)).2]
      (∀ s : Fin 5, jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (X ε)) (Q ε) s) =
        algebraMap ℂ (JetAlgebra N) (z s)) ∧
      ∀ v : MPt,
        jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (X ε))
          (deriv (R.lift.rayPoint ε i z) (τ ε)) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y (Q ε)) (X ε) v)

end ProjectiveTwistorEinsteinGerms.Cards

end
