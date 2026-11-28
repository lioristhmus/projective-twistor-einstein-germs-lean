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

/-- The actual Moser pullback has the scalar derivative given by the
contact-line equation. The variation is the spatial derivative of the
initialized trajectory and satisfies its linearized ODE. -/
def T_6_3_contact_moser_pullback_has_deriv_at : Prop :=
  ∀ (γ : P9Pt → Covector), ∀ (θ : ℝ → ℂ), ∀ (ν : ℂ), ∀ (field : ℝ → P9Pt → P9Pt), ∀ (x : ℝ → P9Pt), ∀ (J : ℝ → P9Pt →L[ℂ] P9Pt), ∀ (t : ℝ), ∀ (v : P9Pt), (DifferentiableAt ℂ γ (x t)) → (HasDerivAt θ ν t) → (HasDerivAt x (field t (x t)) t) → (DifferentiableAt ℂ (field t) (x t)) → (HasDerivAt (fun s => J s v) (fderiv ℂ (field t) (x t) (J t v)) t) → (∀ᶠ u in 𝓝 (x t), generationMoserPathForm γ (θ t) u (field t u) = 0) → (generationMoserPathForm γ (θ t) (x t) (PrescribedMoserField.basis 0) ≠ 0) → (∀ w, generationMoserPathForm γ (θ t) (x t) w = 0 →
      formDeriv (generationMoserPathForm γ (θ t)) (x t) (field t (x t)) w = -(ν * γ (x t) w)) → (let β := fun s => generationMoserPathForm γ (θ s) (x s) (J s v)
    HasDerivAt β (contactMoserRate γ (θ t) ν (field t) (x t) * β t) t)

end ProjectiveTwistorEinsteinGerms.Cards
