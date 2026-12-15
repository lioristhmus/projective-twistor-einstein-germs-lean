module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_graph_spatial_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_spatial_jet_germ_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

private theorem graphSliceDerivative (F : ℂ × MPt → ℂ) (x : MPt)
    (hF : AnalyticAt ℂ F (0, x)) (v : MPt) :
    (fun ε => fderiv ℂ (fun y => F (ε, y)) x v) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ F (ε, x) (0, v) := by
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  filter_upwards [hLine.continuousAt.eventually hF.eventually_analyticAt] with ε he
  have hS : HasFDerivAt (fun y : MPt => (ε, y)) (ContinuousLinearMap.inr ℂ ℂ MPt) x :=
    (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
  have hDiff := (he.differentiableAt.hasFDerivAt.comp x hS).fderiv
  exact congrArg (fun K : MPt →L[ℂ] ℂ => K v) hDiff

theorem S_9_7_adjacent_source_graph_spatial_jets_v1_v1
    (hTrunc : T_6_jet_trunc_truncate)
    (hDiff : T_9_7_spatial_jet_germ_congruence_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_adjacent_source_graph_spatial_jets_v1 := by
  intro N C C' R R' hRd hRd' hAn hAn' U r hRestr x hx i q hq
  have hq₁ : ‖q‖ < R.directionRadius := hq.trans_le (min_le_left _ _)
  have hq₂ : ‖q‖ < R'.directionRadius := hq.trans_le (min_le_right _ _)
  let F := fun u : ℂ × MPt => R'.lift.graph u.1 i u.2 q
  let G := fun u : ℂ × MPt => R.lift.graph u.1 i u.2 q
  let embed : ℂ × MPt → ℂ × MPt × K5Dir := fun p => (p.1, p.2, q)
  have hEmbed : AnalyticAt ℂ embed (0, x) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hSrc : AnalyticAt ℂ
      (fun p : ℂ × MPt × K5Dir => R'.lift.graph p.1 i p.2.1 p.2.2) (embed (0, x)) :=
    hAn'.1 i x hx.2 q hq₂
  have hSrc' : AnalyticAt ℂ
      (fun p : ℂ × MPt × K5Dir => R.lift.graph p.1 i p.2.1 p.2.2) (embed (0, x)) :=
    hAn.1 i x hx.1 q hq₁
  have hF : AnalyticAt ℂ F (0, x) := hSrc.comp hEmbed
  have hG : AnalyticAt ℂ G (0, x) := hSrc'.comp hEmbed
  have hOpen : IsOpen U := isOpen_ball.inter isOpen_ball
  have hLocal : ∀ᶠ y in 𝓝 x, y ∈ U := hOpen.mem_nhds hx
  have hEq : ∀ᶠ y in 𝓝 x,
      jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)) := by
    filter_upwards [hLocal] with y hy
    calc
      _ = restriction N (jetTrunc (N + 1) (fun ε => F (ε, y))) :=
        (hTrunc N (N + 1) (Nat.le_succ N) _).symm
      _ = restriction N (C'.graph i y q) :=
        congrArg (restriction N) ((hRd'.2.2.1.1 i y hy.2 q hq₂).symm)
      _ = C.graph i y q := hRestr y hy i q hq
      _ = _ := hRd.2.2.1.1 i y hy.1 q hq₁
  refine ⟨hEq.self_of_nhds, fun v => ?_⟩
  have hAgree := hDiff MPt N F G x hF hG hEq v
  exact (hCal.1.2.1 N (graphSliceDerivative F x hF v)).trans
    (hAgree.trans (hCal.1.2.1 N (graphSliceDerivative G x hG v)).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
