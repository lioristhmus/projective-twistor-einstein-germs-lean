module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): a function analytic at `(ε, x)` on `ℂ × Point` has an
analytic spatial slice `y ↦ f (ε, y)` at `x`. -/
def T_6_3_spatial_slice_analytic : Prop :=
  ∀ {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point},
    AnalyticAt ℂ f (ε, x) → AnalyticAt ℂ (fun y => f (ε, y)) x

end ProjectiveTwistorEinsteinGerms.Cards
