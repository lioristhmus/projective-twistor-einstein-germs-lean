module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology Interval BigOperators
local notation "Covector" => (P9Pt →L[ℂ] ℂ)

/-- The scalar readout of the horizontal equation is jointly holomorphic in
the same field parameters, path time, and spatial point at every place where
the transverse pivot is a unit. -/
def T_6_3_analytic_at_contact_moser_rate : Prop :=
  ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ (γ : E → P9Pt → Covector), ∀ (θ : E → ℂ), ∀ (ν : ℂ), ∀ (field : E → P9Pt → P9Pt), ∀ (q₀ : E × P9Pt), (AnalyticAt ℂ (fun q : E × P9Pt => γ q.1 q.2) q₀) → (AnalyticAt ℂ θ q₀.1) → (AnalyticAt ℂ (fun q : E × P9Pt => field q.1 q.2) q₀) → (generationMoserPathForm (γ q₀.1) (θ q₀.1) q₀.2 (PrescribedMoserField.basis 0) ≠ 0) → AnalyticAt ℂ (fun q : E × P9Pt => contactMoserRate (γ q.1) (θ q.1) ν (field q.1) q.2) q₀

end ProjectiveTwistorEinsteinGerms.Cards
