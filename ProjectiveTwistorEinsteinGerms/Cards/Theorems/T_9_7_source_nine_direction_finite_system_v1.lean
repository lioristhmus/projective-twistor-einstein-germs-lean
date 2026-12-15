module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- The nine-direction system of an actual source readout is satisfied by its
own inverse metric in the finite ring, in the order of the marked spin frame. -/
def T_9_7_source_nine_direction_finite_system_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout) (x : MPt),
    IsSourceStageReadout C R → IsAnalyticSourceReadout C R →
    x ∈ ball (0 : MPt) R.pointRadius →
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index, R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a) →
    let idx : Fin 4 → Index := ![(0,0), (1,0), (0,1), (1,1)]
    let v := fun j r => jetTrunc N (fun ε =>
      nineSpinEntries (nineGraphCovectors (R.lift.graph ε (false,false)) x j) r)
    let H : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c =>
      jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ (idx r) (idx c))
    let g : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c =>
      jetTrunc N (fun ε => R.lift.auxMetric ε x (idx r) (idx c))
    H.IsSymm ∧ 2 * (H 0 3 - H 1 2) = 4 ∧
      (∀ j, dotProduct (v j) (H.mulVec (v j)) = 0) ∧ H * g = 1

end ProjectiveTwistorEinsteinGerms.Cards

end
