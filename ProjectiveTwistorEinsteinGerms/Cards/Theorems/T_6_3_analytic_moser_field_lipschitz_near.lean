module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter AnalyticRadialLift
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)

/-- A joint analytic field gives a common state Lipschitz bound at nearby
real times. -/
def T_6_3_analytic_moser_field_lipschitz_near : Prop :=
  ∀ (V : ℂ × P9Pt → P9Pt), ∀ (a : ℝ), ∀ (z : P9Pt), (AnalyticAt ℂ V ((a : ℂ),z)) → ∃ (r : ℝ) (L : NNReal), 0 < r ∧
      ∀ᶠ t : ℝ in 𝓝 a, LipschitzOnWith L (fun x => V ((t : ℂ),x)) (Metric.ball z r)

end ProjectiveTwistorEinsteinGerms.Cards
