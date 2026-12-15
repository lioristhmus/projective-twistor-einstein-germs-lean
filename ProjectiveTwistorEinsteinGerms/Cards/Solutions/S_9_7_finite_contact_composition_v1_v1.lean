module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_moving_covector_jet_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

private abbrev ParameterContact := ℂ × P9Pt

private theorem prescribedSliceDerivative {G : ℂ → P9Pt → P9Pt} {p : ParameterContact}
    (hG : DifferentiableAt ℂ (fun x : ParameterContact => G x.1 x.2) p)
    (v : P9Pt) :
    fderiv ℂ (G p.1) p.2 v = fderiv ℂ (fun x : ParameterContact => G x.1 x.2) p (0, v) := by
  have hI : HasFDerivAt (fun x : P9Pt => (p.1, x)) (ContinuousLinearMap.inr ℂ ℂ P9Pt) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact congrArg (fun D : P9Pt →L[ℂ] P9Pt => D v) (hG.hasFDerivAt.comp p.2 hI).fderiv

private theorem jointSliceAnalytic {G : ℂ → P9Pt → P9Pt} {p : ParameterContact}
    (hG : AnalyticAt ℂ (fun x : ParameterContact => G x.1 x.2) p)
    (v : P9Pt) : AnalyticAt ℂ (fun x : ParameterContact => fderiv ℂ (G x.1) x.2 v) p := by
  have h : AnalyticAt ℂ (fun x : ParameterContact =>
      fderiv ℂ (fun y : ParameterContact => G y.1 y.2) x (0, v)) p :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : ℂ), v)).analyticAt _).comp hG.fderiv
  refine h.congr ?_
  filter_upwards [hG.eventually_analyticAt] with x hx
  exact (prescribedSliceDerivative hx.differentiableAt v).symm

private theorem contactFormAnalytic {F V : ParameterContact → P9Pt} {p : ParameterContact}
    (hF : AnalyticAt ℂ F p) (hV : AnalyticAt ℂ V p) :
    AnalyticAt ℂ (fun x => k5Alpha (F x) (V x)) p := by
  let e (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hF' (i : Fin 5) : AnalyticAt ℂ (fun x => F x i) p := ((e i).analyticAt _).comp hF
  have hV' (i : Fin 5) : AnalyticAt ℂ (fun x => V x i) p := ((e i).analyticAt _).comp hV
  exact ((hV' 0).fun_add ((hF' 2).fun_mul (hV' 1))).fun_add ((hF' 3).fun_mul (hV' 4))

private theorem sameContactForm (x v : P9Pt) : k5AlphaCLM x v = k5Alpha x v := by
  simp [k5AlphaCLM, k5Alpha]

theorem S_9_7_finite_contact_composition_v1_v1
    (hMove : T_9_7_moving_covector_jet_congruence_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_contact_composition_v1 := by
  intro N A B c d z w hA hB hc hd hAjet hBjet v
  let X := fun ε => A ε z
  let V := fun ε => fderiv ℂ (A ε) z v
  let dLine := fun ε => d ε (X ε)
  let cLine := fun ε => c ε z
  let F : ParameterContact → P9Pt →L[ℂ] ℂ :=
    fun p => (k5AlphaCLM (B p.1 p.2)).comp (fderiv ℂ (B p.1) p.2)
  let G : ParameterContact → P9Pt →L[ℂ] ℂ := fun p => d p.1 p.2 • k5AlphaCLM p.2
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hX : AnalyticAt ℂ X 0 := hA.comp_of_eq hLine rfl
  have hV : AnalyticAt ℂ V 0 := (jointSliceAnalytic hA v).comp_of_eq hLine rfl
  have hArg : AnalyticAt ℂ (fun ε => (ε, X ε)) 0 := analyticAt_id.prod hX
  have hLineD : AnalyticAt ℂ dLine 0 := hd.comp_of_eq hArg rfl
  have hLineC : AnalyticAt ℂ cLine 0 := hc.comp_of_eq hLine rfl
  have hF (u : P9Pt) : AnalyticAt ℂ (fun p => F p u) (0, w) := by
    have h := contactFormAnalytic hB (jointSliceAnalytic hB u)
    have heq : (fun p => F p u) = (fun p => k5Alpha (B p.1 p.2) (fderiv ℂ (B p.1) p.2 u)) :=
      funext fun p => sameContactForm _ _
    rwa [heq]
  have hG (u : P9Pt) : AnalyticAt ℂ (fun p => G p u) (0, w) := by
    have hu : AnalyticAt ℂ (fun _ : ParameterContact => u) (0, w) := analyticAt_const
    have hs : AnalyticAt ℂ (fun p : ParameterContact => p.2) (0, w) := analyticAt_snd
    have h := hd.fun_mul (contactFormAnalytic hs hu)
    have heq : (fun p => G p u) = (fun p => d p.1 p.2 * k5Alpha p.2 u) := by
      funext p
      change d p.1 p.2 * k5AlphaCLM p.2 u = _
      rw [sameContactForm]
    rwa [heq]
  have hCong := hCal.1.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hConst := hCal.1.2.2.1
  have hLocal : ∀ᶠ y in 𝓝 w, ∀ u,
      jetTrunc N (fun ε => F (ε, y) u) = jetTrunc N (fun ε => G (ε, y) u) := by
    have hSpace : AnalyticAt ℂ (fun y : P9Pt => ((0 : ℂ), y)) w :=
      analyticAt_const.prod analyticAt_id
    filter_upwards [hBjet, hSpace.continuousAt.eventually hd.eventually_analyticAt] with y hB' hDy
    intro u
    have hdY : AnalyticAt ℂ (fun ε => d ε y) 0 :=
      hDy.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hF' : (fun ε => F (ε, y) u) = fun ε => k5Alpha (B ε y) (fderiv ℂ (B ε) y u) :=
      funext fun _ => sameContactForm _ _
    have hG' : (fun ε => G (ε, y) u) = fun ε => d ε y * k5Alpha y u := by
      funext ε
      change d ε y * k5AlphaCLM y u = _
      rw [sameContactForm]
    rw [hF', hG', hB' u, hMul N hdY analyticAt_const, hConst]
  have hMovement :=
    hMove (Fin 5) (Fin 5) N F G X V hX hV hF hG hLocal
  have hFMove : (fun ε => F (ε, X ε) (V ε)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => k5Alpha (B ε (A ε z)) (fderiv ℂ (B ε ∘ A ε) z v)) := by
    filter_upwards [hLine.continuousAt.eventually hA.eventually_analyticAt,
      hArg.continuousAt.eventually hB.eventually_analyticAt] with ε ha hb
    have hAz : AnalyticAt ℂ (A ε) z := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hBz : AnalyticAt ℂ (B ε) (A ε z) := hb.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    change k5AlphaCLM (B ε (A ε z)) (fderiv ℂ (B ε) (A ε z) (fderiv ℂ (A ε) z v)) = _
    rw [sameContactForm, fderiv_comp z hBz.differentiableAt hAz.differentiableAt]
    rfl
  have hGMove : (fun ε => G (ε, X ε) (V ε)) = fun ε => dLine ε * k5Alpha (X ε) (V ε) := by
    funext ε
    change dLine ε * k5AlphaCLM (X ε) (V ε) = _
    rw [sameContactForm]
  have hAform : AnalyticAt ℂ (fun ε => k5Alpha (X ε) (V ε)) 0 :=
    (contactFormAnalytic hA (jointSliceAnalytic hA v)).comp_of_eq hLine rfl
  rw [← hCong N hFMove, hMovement, hGMove, hMul N hLineD hAform]
  change jetTrunc N dLine * jetTrunc N (fun ε => k5Alpha (A ε z) (fderiv ℂ (A ε) z v)) =
    jetTrunc N (fun ε => dLine ε * cLine ε) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)
  rw [hAjet v, hMul N hLineD hLineC, mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards

end
