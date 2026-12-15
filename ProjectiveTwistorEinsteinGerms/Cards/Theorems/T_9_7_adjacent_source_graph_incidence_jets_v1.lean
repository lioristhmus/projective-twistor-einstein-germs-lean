module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- Seeded by the adjacent restriction of the actual graph, the two actual
readouts have the same Legendrian point jets on the common point-angle domain. -/
def T_9_7_adjacent_source_graph_incidence_jets_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (C' : GenerationStage (N + 1))
    (R R' : SourceStageReadout),
    IsSourceStageReadout C R → IsSourceStageReadout C' R' →
    IsAnalyticSourceReadout C R → IsAnalyticSourceReadout C' R' →
    let U := ball (0 : MPt) R.pointRadius ∩ ball (0 : MPt) R'.pointRadius
    let r := min R.directionRadius R'.directionRadius
    (∀ x ∈ U, ∀ i : K5Chart, ∀ q : K5Dir, ‖q‖ < r →
      restriction N (C'.graph i x q) = C.graph i x q) →
    ∀ x ∈ U, ∀ i : K5Chart, ∀ q : K5Dir, ‖q‖ < r →
      ∀ m : Fin 5, jetTrunc N (fun ε => k5Jet1 (R'.lift.graph ε i x) q m) =
        jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i x) q m)


end ProjectiveTwistorEinsteinGerms.Cards

end
