module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_taylor_slice_at_analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_3_spatial_taylor_slice_at_analytic_v1.main {f : ℂ × Point → ℂ} {ε : ℂ}
    (h : AnalyticAt ℂ (fun x => f (ε, x)) 0) :
    spatialTaylorSlice f ε = ActualSpinTaylor.taylor (fun x => f (ε, x)) h := by
  simp only [spatialTaylorSlice, dite_eq_left h]

theorem S_6_3_spatial_taylor_slice_at_analytic_v1 : T_6_3_spatial_taylor_slice_at_analytic := by
  unfold T_6_3_spatial_taylor_slice_at_analytic
  exact S_6_3_spatial_taylor_slice_at_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
