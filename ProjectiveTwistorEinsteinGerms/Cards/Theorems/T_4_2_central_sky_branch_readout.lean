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

/-- Internal auxiliary card (Proposition 4.2). In the actual hit branch through the mark the term from its moving time
is killed by pairing against the marked null direction. -/
def T_4_2_central_sky_branch_readout : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (c : Bool × Bool) (X : MPt → MPt) (U : MPt → ℂ × ℂ),
    (X 0 = 0) →
    (HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0) →
    (DifferentiableAt ℂ U 0) →
    (‖(U 0).1‖ < 5 / 4) →
    (‖(U 0).2‖ < 5 / 4) →
    ∀ (L : MPt →L[ℂ] ℂ),
    (L (nullDir c (U 0)) = 0) →
    ∀ (v : MPt),
    (fderiv ℂ (fun x => L (hitBase c (skyBranch F γ T R (X x) c (U x)).1)) 0 v = L v)

end ProjectiveTwistorEinsteinGerms.Cards
