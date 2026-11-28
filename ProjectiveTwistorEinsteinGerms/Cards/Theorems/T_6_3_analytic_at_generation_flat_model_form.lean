module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

/-- The fixed Darboux one-form is holomorphic as a covector field. -/
def T_6_3_analytic_at_generation_flat_model_form : Prop :=
  ∀ (z : P9Pt), AnalyticAt ℂ k5AlphaCLM z

end ProjectiveTwistorEinsteinGerms.Cards
