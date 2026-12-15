module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- In the actual corrected source, the form read by incidence at the
physical re-hit is the raw contact form through order N. The differential
of the point at the re-hit includes the spatial variation of the hit time. -/
def T_9_7_stored_rehit_raw_contact_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout)
    (L : FiniteSourceMetricLift) (U : K5Chart → Set P9Pt),
    IsFiniteContactStage C → IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    (∀ i, IsOpen (U i) ∧ U i ⊆ C.chart i) →
    (∀ i, ∀ z ∈ U i,
      R.rayDomain i z ∈ 𝓝 (0 : ℂ) ∧ L.physicalHitTime 0 i z = 0 ∧
      R.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => L.physicalHitTime p.1 i p.2) (0, z)) →
    ∀ i : K5Chart, ∀ z ∈ U i, ∀ v : P9Pt,
      let X := fun (ε : ℂ) w => R.lift.rayPoint ε i w (L.physicalHitTime ε i w)
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (X ε z))
        (deriv (R.lift.rayPoint ε i z) (L.physicalHitTime ε i z)) (fderiv ℂ (X ε) z v)) =
        algebraMap ℂ (JetAlgebra N) (k5Alpha z v)

end ProjectiveTwistorEinsteinGerms.Cards

end
