module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- The raw metric at the same moving physical re-hit agrees through
order N with the nonlinear pullback by the actual normal-coordinate map. -/
def T_9_7_developed_raw_metric_at_rehit_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout),
    IsFinitePhysicalRayTransport P Λ C D L A R →
    IsSourceStageReadout C R → L.toRawSourceOpticalLift = R.lift →
    D.pointRadius ≤ R.pointRadius →
    ∀ i : K5Chart, ∀ z ∈ C.chart i,
      let X := fun ε => L.rayPoint ε i z (L.physicalHitTime ε i z)
      let χ := fun p : ℂ × MPt => L.toNormal p.1 p.2
      X 0 ∈ ball (0 : MPt) D.pointRadius → AnalyticAt ℂ X 0 →
      AnalyticAt ℂ χ (0, X 0) →
      (∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => L.metric p.1 p.2 a b) (0, L.toNormal 0 (X 0))) →
      ∀ a b : Index,
        jetTrunc N (fun ε => L.rawMetric ε (X ε) a b) =
          jetTrunc N (fun ε => ActualNonlinearMetricPullback.pullback
            (L.toNormal ε) (L.metric ε) (X ε) a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
