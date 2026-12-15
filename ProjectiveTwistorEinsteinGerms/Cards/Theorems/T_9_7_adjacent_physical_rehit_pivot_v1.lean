module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- The same adjacent finite physical base, developed velocity and radial
frame determine the same two physical angles and the same velocity scale.
The pivot is the unit of the prescribed physical frame and chart. -/
def T_9_7_adjacent_physical_rehit_pivot_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (C' : GenerationStage (N + 1))
    (D D' : GenerationDomains) (R R' : SourceStageReadout)
    (L L' : FiniteSourceMetricLift) (A A' : FinitePhysicalRayFlow) (i : K5Chart) (z : P9Pt),
    let c := P.physicalChart i
    let w := fun ε => L.chartToPhysical ε i z
    let w' := fun ε => L'.chartToPhysical ε i z
    let y := fun ε => hitBase c (w ε)
    let y' := fun ε => hitBase c (w' ε)
    let K := fun ε => A.frame ε (y ε)
    let K' := fun ε => A'.frame ε (y' ε)
    let speed := fun ε => L.projectedVelocityScale ε i z
    let speed' := fun ε => L'.projectedVelocityScale ε i z
    let u := fun (L : FiniteSourceMetricLift) ε =>
      let t := L.physicalHitTime ε i z
      fderiv ℂ (L.toNormal ε) (L.rayPoint ε i z t) (deriv (L.rayPoint ε i z) t)
    IsFinitePhysicalRayTransport P Λ C D L A R →
    IsFinitePhysicalRayTransport P Λ C' D' L' A' R' →
    z ∈ C.chart i → z ∈ C'.chart i →
    AnalyticAt ℂ w 0 → AnalyticAt ℂ w' 0 → AnalyticAt ℂ speed 0 → AnalyticAt ℂ speed' 0 →
    (∀ a b : Index, AnalyticAt ℂ (fun ε => K ε a b) 0 ∧ AnalyticAt ℂ (fun ε => K' ε a b) 0) →
    (K 0).det ≠ 0 →
    (∀ a b : Index, jetTrunc N (fun ε => K ε a b) = jetTrunc N (fun ε => K' ε a b)) →
    jetTruncVec N y = jetTruncVec N y' →
    jetTruncVec N (u L) = jetTruncVec N (u L') →
    jetTruncVec N w = jetTruncVec N w' ∧ jetTrunc N speed = jetTrunc N speed'

end ProjectiveTwistorEinsteinGerms.Cards

end
