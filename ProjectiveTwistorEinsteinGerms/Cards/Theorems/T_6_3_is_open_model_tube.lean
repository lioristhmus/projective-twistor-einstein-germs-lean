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

/-- Statement of `isOpen_modelTube`. -/
def T_6_3_is_open_model_tube : Prop :=
  ∀ (δ : ℝ), ∀ (R : ℝ), IsOpen (k5Tube δ R)

end ProjectiveTwistorEinsteinGerms.Cards
