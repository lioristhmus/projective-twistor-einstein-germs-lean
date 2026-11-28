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

open AnalyticRadialLift Filter Set
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)
local notation "Covector" => (P9Pt →L[ℂ] ℂ)

/-- Statement of `eventually_actualMoser_path_in_open`. -/
def T_6_3_eventually_actual_moser_path_in_open : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (p : U), ∀ (z : P9Pt), ∀ (Φ : U × P9Pt → MoserPath), (ContinuousAt Φ (p,z)) → (Φ (p,z) = ContinuousMap.const Segment z) → ∀ (O : Set (U × ℂ × P9Pt)), (IsOpen O) → (∀ s : Segment, (p,((s : ℝ) : ℂ),z) ∈ O) → ∀ᶠ q in 𝓝 (p,z), ∀ s : Segment, (q.1,((s : ℝ) : ℂ),Φ q s) ∈ O

end ProjectiveTwistorEinsteinGerms.Cards
