module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_inverse_pullback_velocity_sign_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

private abbrev TimePhase := ℂ × F1PhasePt

theorem S_9_7_inverse_pullback_velocity_sign_v1_v1 : T_9_7_inverse_pullback_velocity_sign_v1 := by
  intro Φ I q P C A hΦ hI hP hLeft
  have h0 : I (C (0, q)) = q := by
    have h : ((0 : ℂ), q) ∈ {x : TimePhase | I (C x) = x.2} := mem_of_mem_nhds hLeft
    exact h
  have hA : AnalyticAt ℂ A (C (0, q)) := hP.comp_of_eq hI h0
  have hC : AnalyticAt ℂ C (0, q) := analyticAt_fst.prod hΦ
  have hR : AnalyticAt ℂ (fun x : TimePhase => P x.2) (0, q) := hP.comp analyticAt_snd
  have hEq : A ∘ C =ᶠ[𝓝 ((0 : ℂ), q)] (fun x => P x.2) := hLeft.mono fun _ h => congrArg P h
  refine ⟨hA, ?_⟩
  filter_upwards [hEq.eventually_nhds, hΦ.eventually_analyticAt,
    hC.continuousAt.eventually hA.eventually_analyticAt, hR.eventually_analyticAt] with x hx hΦx hAx hRx
  let e : TimePhase := (1, 0)
  let p := ContinuousLinearMap.snd ℂ ℂ F1PhasePt
  let L := (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod (fderiv ℂ Φ x)
  have hDx : HasFDerivAt C L x :=
    (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).hasFDerivAt.prodMk hΦx.differentiableAt.hasFDerivAt
  have hDx' := hAx.differentiableAt.hasFDerivAt.comp x hDx
  have hRx' : HasFDerivAt (fun y : TimePhase => P y.2)
      ((fderiv ℂ (fun y : TimePhase => P y.2) x).comp
        ((0 : TimePhase →L[ℂ] ℂ).prod p)) x := by
    have hS : HasFDerivAt (fun y : TimePhase => (x.1, y.2)) ((0 : TimePhase →L[ℂ] ℂ).prod p) x :=
      (hasFDerivAt_const x.1 x).prodMk p.hasFDerivAt
    exact hRx.differentiableAt.hasFDerivAt.comp x hS
  have hGerm : A ∘ C =ᶠ[𝓝 x] fun y => P y.2 := hx
  have hDer := (hDx'.congr_of_eventuallyEq hGerm.symm).unique hRx'
  have hTime := congrArg (fun B : TimePhase →L[ℂ] ℂ => B e) hDer
  change fderiv ℂ A (C x) (1, fderiv ℂ Φ x e) =
    fderiv ℂ (fun y : TimePhase => P y.2) x (0, 0) at hTime
  have hSum : (1, fderiv ℂ Φ x e) = e + (0, fderiv ℂ Φ x e) := by
    change (1, fderiv ℂ Φ x e) = ((1 : ℂ) + 0, 0 + fderiv ℂ Φ x e)
    rw [add_zero, zero_add]
  rw [hSum, map_add] at hTime
  change fderiv ℂ A (C x) e + fderiv ℂ A (C x) (0, fderiv ℂ Φ x e) =
    fderiv ℂ (fun y : TimePhase => P y.2) x 0 at hTime
  rw [map_zero] at hTime
  calc
    fderiv ℂ A (C x) e =
        (fderiv ℂ A (C x) e + fderiv ℂ A (C x) (0, fderiv ℂ Φ x e)) -
          fderiv ℂ A (C x) (0, fderiv ℂ Φ x e) := by ring
    _ = _ := by rw [hTime, zero_sub]

end ProjectiveTwistorEinsteinGerms.Cards

end
