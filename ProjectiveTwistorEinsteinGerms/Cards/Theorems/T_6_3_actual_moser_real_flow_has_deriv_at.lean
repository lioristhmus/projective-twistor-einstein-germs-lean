module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)

/-- Statement of `actualMoserRealFlow_hasDerivAt`. -/
def T_6_3_actual_moser_real_flow_has_deriv_at : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (g : U → MetricField), ∀ (F : U → Point → Matrix Index Index ℂ), ∀ (q : U × P9Pt), ∀ (f : MoserPath), (MoserPathSolves (actualMoserRescaledField P i g F) q f) → ∀ (t : ℝ), (t ∈ Icc (0 : ℝ) 1) → HasDerivAt (actualMoserRealFlow f)
      (actualGenerationMoserField P i g F (q.1,(t : ℂ),actualMoserRealFlow f t)) t

end ProjectiveTwistorEinsteinGerms.Cards
