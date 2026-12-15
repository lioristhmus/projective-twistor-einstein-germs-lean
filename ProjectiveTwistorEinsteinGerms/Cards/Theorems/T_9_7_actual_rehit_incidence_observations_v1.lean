module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The actual moving re-hit satisfies the raw incidence observations at the fixed
source angles through degree N, and its normal coordinate is on the actual
physical chart hyperplane through the same degree. -/
def T_9_7_actual_rehit_incidence_observations_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout)
    (i : K5Chart) (z : P9Pt),
    let τ := fun ε => L.physicalHitTime ε i z
    let X := fun ε => L.rayPoint ε i z (τ ε)
    let q := ![z 2, z 4]
    let a := (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    IsFiniteContactStage C → IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    IsSourceSelectedTractor Λ C R → L.toRawSourceOpticalLift = R.lift →
    IsFinitePhysicalRayTransport P Λ C D L A R →
    z ∈ C.chart i → AnalyticAt ℂ τ 0 → τ 0 = 0 →
    AnalyticAt ℂ X 0 ∧
    (∀ m : Fin 5, jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (X ε)) q m) =
      algebraMap ℂ (JetAlgebra N) (z m)) ∧
    jetTrunc N (fun ε => L.toNormal ε (X ε) a) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
