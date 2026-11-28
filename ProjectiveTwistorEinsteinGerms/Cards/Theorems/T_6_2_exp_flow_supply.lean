module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- The raw exponential-flow interface holds (`fnc_expFlowSupply` of finite-normalization-cartan v012). -/
def T_6_2_exp_flow_supply : Prop :=
  FNCExpFlowSupply

end ProjectiveTwistorEinsteinGerms.Cards
