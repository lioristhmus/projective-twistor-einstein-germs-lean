module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The physical re-hit base in the fixed chart has the same finite
spatial derivative as the developed raw ray at its moving hit time. -/
def T_9_7_physical_rehit_base_spatial_jet_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout),
    IsFiniteContactStage C →
    IsFinitePhysicalRayTransport P Λ C D L A R →
    ∀ i : K5Chart, ∀ z ∈ C.chart i,
      let X := fun (ε : ℂ) w => L.rayPoint ε i w (L.physicalHitTime ε i w)
      let Y := fun (ε : ℂ) w => L.toNormal ε (X ε w)
      let Y' := fun (ε : ℂ) w => hitBase (P.physicalChart i) (L.chartToPhysical ε i w)
      AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 p.2) (0, z) →
      AnalyticAt ℂ (fun p : ℂ × P9Pt => Y' p.1 p.2) (0, z) →
      ∀ v : P9Pt, ∀ a : Index,
        jetTrunc N (fun ε => fderiv ℂ (Y ε) z v a) =
          jetTrunc N (fun ε => fderiv ℂ (Y' ε) z v a)

end ProjectiveTwistorEinsteinGerms.Cards

end
