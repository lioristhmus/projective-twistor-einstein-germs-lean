module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- The adjacent graph and density restrictions of the actual fixed-rule
transcript identify the auxiliary and raw metric jets on the common
source point ball. The marked symmetry propagates on both analytic readouts. -/
def T_9_7_adjacent_source_metrics_from_restricted_graph_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k),
    let R := E.readout N p
    let R' := E.readout (N + 1) p
    let U := ball (0 : MPt) R.pointRadius ∩ ball (0 : MPt) R'.pointRadius
    let r := min R.directionRadius R'.directionRadius
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    (∀ x ∈ U, ∀ i : K5Chart, ∀ q : K5Dir, ‖q‖ < r →
      restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) →
    (∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) →
    ∀ x ∈ U, ∀ a b : Index,
        jetTrunc N (fun ε => R'.lift.auxMetric ε x a b) =
          jetTrunc N (fun ε => R.lift.auxMetric ε x a b) ∧
        jetTrunc N (fun ε => R'.lift.rawMetric ε x a b) =
          jetTrunc N (fun ε => R.lift.rawMetric ε x a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
