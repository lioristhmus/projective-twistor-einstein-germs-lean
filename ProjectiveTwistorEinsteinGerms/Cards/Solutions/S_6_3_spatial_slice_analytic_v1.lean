module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_slice_analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_3_spatial_slice_analytic_v1.main {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun y => f (ε, y)) x := by
  have hline : AnalyticAt ℂ (fun y : Point => (ε, y)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp_of_eq (g := f) (f := fun y => (ε, y)) h hline rfl

theorem S_6_3_spatial_slice_analytic_v1 : T_6_3_spatial_slice_analytic := by
  unfold T_6_3_spatial_slice_analytic
  exact S_6_3_spatial_slice_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
