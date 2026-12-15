module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_aux_metric_at_rehit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

theorem S_9_7_stored_aux_metric_at_rehit_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_stored_aux_metric_at_rehit_v1 := by
  intro N C R L hRead hAn i z hz τ X hτ0 hτ hX0 a b
  let G := fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b
  let H := fun p : ℂ × MPt => R.lift.density p.1 p.2 ^ 2 * R.lift.rawMetric p.1 p.2 a b
  have hG : AnalyticAt ℂ G (0, X 0) := hAn.2.2.1 (X 0) hX0 a b
  have hDensity : AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.density p.1 p.2) (0, X 0) :=
    (hRead.2.2.2.1 (X 0) hX0).1
  have hMetric : AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.rawMetric p.1 p.2 a b) (0, X 0) :=
    (hRead.2.2.2.1 (X 0) hX0).2 a b
  have hH : AnalyticAt ℂ H (0, X 0) := (hDensity.pow 2).fun_mul hMetric
  have hRay := (hAn.2.2.2.2.1 i z (Or.inl (Or.inl hz))).1
  have hX : AnalyticAt ℂ X 0 := by
    apply AnalyticAt.pi
    intro c
    have hArg : AnalyticAt ℂ (fun ε => (ε, z, τ ε)) 0 :=
      analyticAt_id.prod (analyticAt_const.prod hτ)
    exact (hRay c).comp_of_eq hArg (by rw [hτ0])
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hDom : ∀ᶠ x in 𝓝 (X 0), x ∈ ball (0 : MPt) R.pointRadius :=
    isOpen_ball.mem_nhds hX0
  have hAt : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (X 0) :=
    continuousAt_const.prodMk continuousAt_id
  let E := fun p : ℂ × MPt => G p - H p
  have hE : AnalyticAt ℂ E (0, X 0) := hG.fun_sub hH
  have hEz : ∀ᶠ x in 𝓝 (X 0), jetTrunc N (fun ε => E (ε, x)) = 0 := by
    filter_upwards [hDom, hAt.eventually hG.eventually_analyticAt,
      hAt.eventually hH.eventually_analyticAt] with x hx hg hh
    have hline : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
    have hGx : AnalyticAt ℂ (fun ε => G (ε, x)) 0 := hg.comp_of_eq hline rfl
    have hHx : AnalyticAt ℂ (fun ε => H (ε, x)) 0 := hh.comp_of_eq hline rfl
    have hRaw : jetTrunc N (fun ε => G (ε, x)) = jetTrunc N (fun ε => H (ε, x)) :=
      (hRead.2.2.1.2.2.2.1 x hx).2 a b
    change jetTrunc N (fun ε => G (ε, x) - H (ε, x)) = 0
    rw [hSub N hGx hHx, hRaw, sub_self]
  have hComp : AnalyticAt ℂ (fun ε => (ε, X ε)) 0 := analyticAt_id.prod hX
  have hGx : AnalyticAt ℂ (fun ε => G (ε, X ε)) 0 := hG.comp_of_eq hComp rfl
  have hHx : AnalyticAt ℂ (fun ε => H (ε, X ε)) 0 := hH.comp_of_eq hComp rfl
  have h := hCal.2.1.2.2.2.2.2.2.2.1 N E X hE
    (fun c => ((ContinuousLinearMap.proj (R := ℂ) c : MPt →L[ℂ] ℂ).analyticAt _).comp hX) hEz
  change jetTrunc N (fun ε => G (ε, X ε) - H (ε, X ε)) = 0 at h
  rw [hSub N hGx hHx] at h
  exact sub_eq_zero.mp h

end ProjectiveTwistorEinsteinGerms.Cards

end
