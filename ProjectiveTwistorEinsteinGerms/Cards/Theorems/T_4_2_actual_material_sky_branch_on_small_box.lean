module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.ActualMaterialSkyBranchJoint.actualMaterialSkyBranch_analyticOn_smallBox): joint metric regularity at the mark gives a box on which the original sky selector of every spin chart is jointly analytic in the family parameter, base point and spin directions. -/
def T_4_2_actual_material_sky_branch_on_small_box : Prop :=
  ∀ (g : ℂ → MetricField) (E : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point) {ρ R K T : ℝ},
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) →
    (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0,0)) →
    (∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ c : Bool × Bool,
    AnalyticOnNhd ℂ (fun q : MaterialSkyParameter ℂ =>
      skyBranch (E q.1) (γ q.1) T R q.2.1 c q.2.2) (materialSkyDomain (ball 0 a) r))

end ProjectiveTwistorEinsteinGerms.Cards
