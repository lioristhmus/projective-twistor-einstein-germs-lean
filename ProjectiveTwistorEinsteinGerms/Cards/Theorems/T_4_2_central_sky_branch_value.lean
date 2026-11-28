module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (Proposition 4.2). The actual fixed-chart branch of the sky through the mark has time zero and speed one. -/
def T_4_2_central_sky_branch_value : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (c : Bool × Bool) (q : ℂ × ℂ),
    (‖q.1‖ < 5 / 4) →
    (‖q.2‖ < 5 / 4) →
    (skyBranch F γ T R 0 c q = (![0, 0, 0, q.1, q.2], 1, 0))

end ProjectiveTwistorEinsteinGerms.Cards
