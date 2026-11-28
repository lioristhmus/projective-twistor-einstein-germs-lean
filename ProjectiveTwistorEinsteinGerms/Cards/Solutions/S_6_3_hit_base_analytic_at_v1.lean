module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

private theorem modelCoordinate_analyticAt (w : P9Pt) (j : Fin 5) :
    AnalyticAt ℂ (fun x : P9Pt => x j) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt w

private theorem hitBase_analyticAt (c : Bool × Bool) (w : P9Pt) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact modelCoordinate_analyticAt w 0
  · exact modelCoordinate_analyticAt w 1
  · exact modelCoordinate_analyticAt w 2

/-- The card `T_6_3_hit_base_analytic_at`. -/
theorem S_6_3_hit_base_analytic_at_v1 :
    T_6_3_hit_base_analytic_at := by
  unfold T_6_3_hit_base_analytic_at
  intro c w
  exact @hitBase_analyticAt c w

end ProjectiveTwistorEinsteinGerms.Cards
