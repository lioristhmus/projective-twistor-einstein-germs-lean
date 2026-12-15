module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric

/-- At a shared retained point, the same truncated auxiliary metric and the
same truncated density of two adjacent actual readouts determine the same
raw metric. The density's degree-zero unit is supplied by the actual stage. -/
def T_9_7_adjacent_raw_metric_from_auxiliary_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (C' : GenerationStage (N + 1))
    (R R' : SourceStageReadout) (x : MPt),
    IsSourceStageReadout C R → IsSourceStageReadout C' R' →
    x ∈ ball (0 : MPt) R.pointRadius → x ∈ ball (0 : MPt) R'.pointRadius →
    residue N (C.density x) = 1 →
    restriction N (C'.density x) = C.density x →
    (∀ a b : Index, jetTrunc N (fun ε => R'.lift.auxMetric ε x a b) =
      jetTrunc N (fun ε => R.lift.auxMetric ε x a b)) →
    ∀ a b : Index, jetTrunc N (fun ε => R'.lift.rawMetric ε x a b) =
      jetTrunc N (fun ε => R.lift.rawMetric ε x a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
