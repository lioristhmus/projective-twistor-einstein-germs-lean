module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): where the spatial slice at amplitude `ε` is analytic at the
origin, `spatialTaylorSlice f ε` is its actual spatial Taylor series. -/
def T_6_3_spatial_taylor_slice_at_analytic : Prop :=
  ∀ {f : ℂ × Point → ℂ} {ε : ℂ} (h : AnalyticAt ℂ (fun x => f (ε, x)) 0),
    spatialTaylorSlice f ε = ActualSpinTaylor.taylor (fun x => f (ε, x)) h

end ProjectiveTwistorEinsteinGerms.Cards
