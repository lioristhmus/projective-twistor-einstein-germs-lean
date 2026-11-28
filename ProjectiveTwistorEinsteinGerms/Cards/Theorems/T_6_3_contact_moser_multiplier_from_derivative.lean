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

/-- The multiplier obtained from the scalar ODE is a unit everywhere, and
it acts on the pullback of the contact form at every real path time. -/
def T_6_3_contact_moser_multiplier_from_derivative : Prop :=
  ∀ {a : ℝ}, ∀ {b : ℝ}, (a ≤ b) → ∀ (rate : ℝ → ℂ), ∀ (β : ℝ → ℂ), (Continuous rate) → (∀ t ∈ Set.Icc a b, HasDerivAt β (rate t * β t) t) → (∀ t, contactMoserMultiplier a rate t ≠ 0) ∧
    ∀ t ∈ Set.Icc a b, β t = contactMoserMultiplier a rate t * β a

end ProjectiveTwistorEinsteinGerms.Cards
