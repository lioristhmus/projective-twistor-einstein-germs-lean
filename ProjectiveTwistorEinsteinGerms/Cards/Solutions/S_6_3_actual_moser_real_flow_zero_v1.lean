module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_zero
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

private theorem actualMoserRealFlow_zero (f : MoserPath) :
    actualMoserRealFlow f 0 = f moserInitialTime := by
  have h : ((0 : ℝ) + 1) / 3 = (moserInitialTime : ℝ) := by norm_num [moserInitialTime]
  simp only [actualMoserRealFlow, h, moserPathAt, Set.projIcc_of_mem zero_le_one moserInitialTime.2]

/-- The card `T_6_3_actual_moser_real_flow_zero`. -/
theorem S_6_3_actual_moser_real_flow_zero_v1 :
    T_6_3_actual_moser_real_flow_zero := by
  unfold T_6_3_actual_moser_real_flow_zero
  intro f
  exact @actualMoserRealFlow_zero f

end ProjectiveTwistorEinsteinGerms.Cards
