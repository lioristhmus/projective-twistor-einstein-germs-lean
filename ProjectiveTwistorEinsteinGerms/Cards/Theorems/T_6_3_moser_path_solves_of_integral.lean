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

/-- The integral equation constructed before evaluation at time one
supplies the ordinary real ODE on the interior of the rescaled interval. -/
def T_6_3_moser_path_solves_of_integral : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (Y : U × ℂ × P9Pt → P9Pt), ∀ (q : U × P9Pt), ∀ (f : MoserPath), (∀ s : Segment, AnalyticAt ℂ Y (q.1,((s : ℝ) : ℂ),f s)) → (∀ s : Segment, f s = q.2 + (∫ t in (moserInitialTime : ℝ)..(s : ℝ),
      Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),moserPathAt f t))) → MoserPathSolves Y q f

end ProjectiveTwistorEinsteinGerms.Cards
