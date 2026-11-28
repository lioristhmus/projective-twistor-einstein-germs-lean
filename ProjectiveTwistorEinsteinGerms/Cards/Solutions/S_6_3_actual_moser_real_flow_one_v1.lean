module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_one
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

private theorem actualMoserRealFlow_one (f : MoserPath) :
    actualMoserRealFlow f 1 = f moserFinalTime := by
  have h : ((1 : ℝ) + 1) / 3 = (moserFinalTime : ℝ) := by norm_num [moserFinalTime]
  simp only [actualMoserRealFlow, h, moserPathAt, Set.projIcc_of_mem zero_le_one moserFinalTime.2]

/-- The card `T_6_3_actual_moser_real_flow_one`. -/
theorem S_6_3_actual_moser_real_flow_one_v1 :
    T_6_3_actual_moser_real_flow_one := by
  unfold T_6_3_actual_moser_real_flow_one
  intro f
  exact @actualMoserRealFlow_one f

end ProjectiveTwistorEinsteinGerms.Cards
