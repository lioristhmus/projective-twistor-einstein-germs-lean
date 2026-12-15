module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- At the same finite re-hit, the pulled-back physical Hilbert form
times the stored affine slope is the corrected raw contact form.
The Hilbert form here has no Moser frame sign inserted. -/
def T_9_7_physical_rehit_hilbert_gauge_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout) (U : K5Chart → Set P9Pt),
    IsFiniteContactStage C →
    IsFinitePhysicalRayTransport P Λ C D L A R →
    IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    L.toRawSourceOpticalLift = R.lift → D.pointRadius ≤ R.pointRadius →
    (∀ i, IsOpen (U i) ∧ U i ⊆ C.chart i) →
    (∀ i, ∀ z ∈ U i,
      R.rayDomain i z ∈ 𝓝 (0 : ℂ) ∧ L.physicalHitTime 0 i z = 0 ∧
      R.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => L.physicalHitTime p.1 i p.2) (0, z)) →
    ∀ i : K5Chart, ∀ z ∈ U i,
      let X := fun (ε : ℂ) w => R.lift.rayPoint ε i w (L.physicalHitTime ε i w)
      let Y := fun (ε : ℂ) w => L.toNormal ε (X ε w)
      let H := fun (ε : ℂ) w => L.chartToPhysical ε i w
      let Y' := fun (ε : ℂ) w => hitBase (P.physicalChart i) (H ε w)
      X 0 z ∈ ball (0 : MPt) D.pointRadius →
      Y 0 z = Y' 0 z →
      AnalyticAt ℂ (fun p : ℂ × MPt => L.toNormal p.1 p.2) (0, X 0 z) →
      (∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => L.metric p.1 p.2 a b) (0, Y 0 z) ∧
        AnalyticAt ℂ (fun p : ℂ × MPt => A.frame p.1 p.2 a b) (0, Y' 0 z)) →
      AnalyticAt ℂ (fun p : ℂ × P9Pt => H p.1 p.2) (0, z) →
      AnalyticAt ℂ (fun ε => L.projectedVelocityScale ε i z) 0 →
      AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 →
      ∀ v : P9Pt,
        jetTrunc N (fun ε =>
          L.affineSlope ε i z *
            hilbertForm (L.metric ε) (A.frame ε) P.physicalChart i (H ε z)
              (fderiv ℂ (H ε) z v)) =
          algebraMap ℂ (JetAlgebra N) (k5Alpha z v)

end ProjectiveTwistorEinsteinGerms.Cards

end
