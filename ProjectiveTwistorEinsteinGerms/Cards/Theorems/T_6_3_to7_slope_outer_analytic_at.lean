module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric
open scoped Topology

/-- Statement of `to7SlopeOuter_analyticAt`. -/
def T_6_3_to7_slope_outer_analytic_at : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ [DecidableEq ι], ∀ {σ : ℂ × (ι → ℂ) → ℂ}, ∀ {f : ℂ × (ι → ℂ) → ℂ}, ∀ {A : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {p₀ : ℂ × (ι → ℂ)}, (AnalyticAt ℂ σ p₀) → (AnalyticAt ℂ f p₀) → (∀ a b, AnalyticAt ℂ (fun p => A p a b) p₀) → ((A p₀).det ≠ 0) → AnalyticAt ℂ (to7SlopeOuter σ f A) p₀

end ProjectiveTwistorEinsteinGerms.Cards
