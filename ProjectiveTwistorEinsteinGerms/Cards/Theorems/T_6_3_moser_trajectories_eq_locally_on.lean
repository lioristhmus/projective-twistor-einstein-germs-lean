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

/-- Local equality can be tested on a closed time interval, including at
its endpoints, if the two derivatives are given there. -/
def T_6_3_moser_trajectories_eq_locally_on : Prop :=
  ∀ (V : ℝ → P9Pt → P9Pt), ∀ (f : ℝ → P9Pt), ∀ (g : ℝ → P9Pt), ∀ (B : Set P9Pt), ∀ (L : NNReal), ∀ (a : ℝ), ∀ (I : Set ℝ), (OrdConnected I) → (a ∈ I) → (ContinuousOn f I) → (ContinuousOn g I) → (∀ᶠ t in 𝓝 a, LipschitzOnWith L (V t) B) → (∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt f (V t (f t)) t ∧ f t ∈ B) → (∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt g (V t (g t)) t ∧ g t ∈ B) → (f a = g a) → ∀ᶠ b in 𝓝 a, b ∈ I → f b = g b

end ProjectiveTwistorEinsteinGerms.Cards
