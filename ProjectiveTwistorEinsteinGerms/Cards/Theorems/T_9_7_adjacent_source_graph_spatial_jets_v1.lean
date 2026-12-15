module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- Adjacent actual graph readouts with the same truncated graph have both
the same value and the same spatial first jet on the common ball. -/
def T_9_7_adjacent_source_graph_spatial_jets_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (C' : GenerationStage (N + 1))
    (R R' : SourceStageReadout),
    IsSourceStageReadout C R → IsSourceStageReadout C' R' →
    IsAnalyticSourceReadout C R → IsAnalyticSourceReadout C' R' →
    let U := ball (0 : MPt) R.pointRadius ∩ ball (0 : MPt) R'.pointRadius
    let r := min R.directionRadius R'.directionRadius
    (∀ x ∈ U, ∀ i : K5Chart, ∀ q : K5Dir, ‖q‖ < r →
      restriction N (C'.graph i x q) = C.graph i x q) →
    ∀ x ∈ U, ∀ i : K5Chart, ∀ q : K5Dir, ‖q‖ < r →
      jetTrunc N (fun ε => R'.lift.graph ε i x q) =
        jetTrunc N (fun ε => R.lift.graph ε i x q) ∧
      ∀ v : MPt, jetTrunc N (fun ε => fderiv ℂ (fun y => R'.lift.graph ε i y q) x v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y q) x v)

end ProjectiveTwistorEinsteinGerms.Cards

end
