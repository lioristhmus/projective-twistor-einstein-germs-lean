module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology BigOperators
open PrescribedMoserField

/-- Solve the manuscript's prescribed Moser equations with the actual
coordinate form and exterior derivative, without assuming a preexisting
field. All arguments may vary jointly with position, path time and amplitude. -/
def T_6_3_construct_analytic_field : Prop :=
  ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ (α : E → P9Pt → P9Pt →L[ℂ] ℂ), ∀ (γ : E → P9Pt →L[ℂ] ℂ), ∀ (x : E → P9Pt), ∀ (p : E), (∀ i, AnalyticAt ℂ (fun e => α e (x e) (basis i)) p) → (∀ i, AnalyticAt ℂ (fun e => γ e (basis i)) p) → (∀ j i, AnalyticAt ℂ (fun e => formDeriv (α e) (x e) (basis j) (basis i)) p) → (α p (x p) = k5AlphaCLM (x p)) → (fderiv ℂ (α p) (x p) = fderiv ℂ k5AlphaCLM (x p)) → (let field := fun e => canonicalField (α e) (γ e) (x e)
    AnalyticAt ℂ field p ∧
      ∀ᶠ e in 𝓝 p, ∀ v : P9Pt, v = field e ↔
        α e (x e) v = 0 ∧ ∀ w, α e (x e) w = 0 → formDeriv (α e) (x e) v w = -γ e w)

end ProjectiveTwistorEinsteinGerms.Cards
