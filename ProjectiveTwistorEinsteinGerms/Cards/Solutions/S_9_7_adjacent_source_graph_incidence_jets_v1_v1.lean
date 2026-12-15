module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_graph_incidence_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_spatial_jet_germ_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

private theorem graphAngleDerivative (F : ℂ × K5Dir → ℂ) (x : K5Dir)
    (hF : AnalyticAt ℂ F (0, x)) (v : K5Dir) :
    (fun ε => fderiv ℂ (fun y => F (ε, y)) x v) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ F (ε, x) (0, v) := by
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  filter_upwards [hLine.continuousAt.eventually hF.eventually_analyticAt] with ε he
  have hS : HasFDerivAt (fun y : K5Dir => (ε, y)) (ContinuousLinearMap.inr ℂ ℂ K5Dir) x :=
    (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
  have hDiff := (he.differentiableAt.hasFDerivAt.comp x hS).fderiv
  exact congrArg (fun K : K5Dir →L[ℂ] ℂ => K v) hDiff

theorem S_9_7_adjacent_source_graph_incidence_jets_v1_v1
    (hTrunc : T_6_jet_trunc_truncate)
    (hDiff : T_9_7_spatial_jet_germ_congruence_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_adjacent_source_graph_incidence_jets_v1 := by
  intro N C C' R R' hRd hRd' hAn hAn' U r hRestr x hx i q hq
  let F := fun u : ℂ × K5Dir => R'.lift.graph u.1 i x u.2
  let G := fun u : ℂ × K5Dir => R.lift.graph u.1 i x u.2
  let embed := fun p : ℂ × K5Dir => (p.1, x, p.2)
  have hEmbed : AnalyticAt ℂ embed (0, q) :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hq₁ : ‖q‖ < R.directionRadius := hq.trans_le (min_le_left _ _)
  have hq₂ : ‖q‖ < R'.directionRadius := hq.trans_le (min_le_right _ _)
  have hF₁ : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => R'.lift.graph p.1 i p.2.1 p.2.2)
      (embed (0,q)) := hAn'.1 i x hx.2 q hq₂
  have hG₁ : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => R.lift.graph p.1 i p.2.1 p.2.2)
      (embed (0,q)) := hAn.1 i x hx.1 q hq₁
  have hF : AnalyticAt ℂ F (0, q) := hF₁.comp hEmbed
  have hG : AnalyticAt ℂ G (0, q) := hG₁.comp hEmbed
  have hNear : ∀ᶠ u : K5Dir in 𝓝 q, u ∈ Metric.ball 0 r :=
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)
  have hEq : ∀ᶠ y in 𝓝 q,
      jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)) := by
    filter_upwards [hNear] with y hy
    have hy' := mem_ball_zero_iff.mp hy
    have hL : ‖y‖ < R.directionRadius := hy'.trans_le (min_le_left _ _)
    have hR : ‖y‖ < R'.directionRadius := hy'.trans_le (min_le_right _ _)
    calc
      _ = restriction N (jetTrunc (N + 1) (fun ε => F (ε, y))) :=
        (hTrunc N (N + 1) (Nat.le_succ N) _).symm
      _ = restriction N (C'.graph i x y) :=
        congrArg (restriction N) ((hRd'.2.2.1.1 i x hx.2 y hR).symm)
      _ = C.graph i x y := hRestr x hx i y hy'
      _ = _ := hRd.2.2.1.1 i x hx.1 y hL
  have hDeriv (v : K5Dir) :
      jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε, y)) q v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => G (ε, y)) q v) := by
    have hAgree := hDiff K5Dir N F G q hF hG hEq v
    exact (hCal.1.2.1 N (graphAngleDerivative F q hF v)).trans
      (hAgree.trans (hCal.1.2.1 N (graphAngleDerivative G q hG v)).symm)
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
  have hDerivA (K : ℂ × K5Dir → ℂ) (hK : AnalyticAt ℂ K (0, q)) (v : K5Dir) :
      AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => K (ε,y)) q v) 0 := by
    have hd := ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hK.fderiv
    exact (hd.comp (f := fun ε : ℂ => (ε, q)) hLine).congr (graphAngleDerivative K q hK v).symm
  have hF₀ : AnalyticAt ℂ (fun ε => F (ε,q)) 0 := hF.comp (f := fun ε : ℂ => (ε, q)) hLine
  have hG₀ : AnalyticAt ℂ (fun ε => G (ε,q)) 0 := hG.comp (f := fun ε : ℂ => (ε, q)) hLine
  have hProd := hCal.1.2.2.2.2.2.2.1
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hNeg := hCal.1.2.2.2.2.2.2.2.1
  intro m
  fin_cases m
  · let v : K5Dir := Pi.single 0 1
    let df := fun ε => fderiv ℂ (fun y => F (ε,y)) q v
    let dg := fun ε => fderiv ℂ (fun y => G (ε,y)) q v
    have hConst : AnalyticAt ℂ (fun _ : ℂ => q 0) 0 := analyticAt_const
    have hf : AnalyticAt ℂ df 0 := hDerivA F hF v
    have hg : AnalyticAt ℂ dg 0 := hDerivA G hG v
    have hf' : AnalyticAt ℂ (fun ε => q 0 * df ε) 0 := hConst.fun_mul hf
    have hg' : AnalyticAt ℂ (fun ε => q 0 * dg ε) 0 := hConst.fun_mul hg
    change jetTrunc N (fun ε => F (ε,q) - q 0 * df ε) =
      jetTrunc N (fun ε => G (ε,q) - q 0 * dg ε)
    have hValue : jetTrunc N (fun ε => F (ε,q)) = jetTrunc N (fun ε => G (ε,q)) := hEq.self_of_nhds
    have hDiffValue : jetTrunc N df = jetTrunc N dg := hDeriv v
    calc
      _ = jetTrunc N (fun ε => F (ε,q)) - jetTrunc N (fun _ => q 0) * jetTrunc N df :=
        (hSub N hF₀ hf').trans (congrArg (_ - ·) (hProd N hConst hf))
      _ = jetTrunc N (fun ε => G (ε,q)) - jetTrunc N (fun _ => q 0) * jetTrunc N dg := by
        rw [hValue, hDiffValue]
      _ = _ := ((hSub N hG₀ hg').trans (congrArg (_ - ·) (hProd N hConst hg))).symm
  · exact hDeriv (Pi.single 0 1)
  · rfl
  · change jetTrunc N (fun ε => -fderiv ℂ (fun y => F (ε,y)) q (Pi.single 1 1)) =
      jetTrunc N (fun ε => -fderiv ℂ (fun y => G (ε,y)) q (Pi.single 1 1))
    rw [hNeg N (hDerivA F hF _), hNeg N (hDerivA G hG _), hDeriv]
  · rfl


end ProjectiveTwistorEinsteinGerms.Cards

end
