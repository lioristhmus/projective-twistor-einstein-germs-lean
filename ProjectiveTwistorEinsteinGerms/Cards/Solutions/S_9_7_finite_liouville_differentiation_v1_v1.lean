module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_liouville_differentiation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_jet_germ_differentiation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped BigOperators Topology

private abbrev TimePhase := ℂ × F1PhasePt

private def baseCoord (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def momCoord (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def liouvillePair (x v : F1PhasePt) : ℂ := ∑ i : Fin 3, x.2 i * v.1 i

private def liouvilleTwoForm (u v : F1PhasePt) : ℂ := liouvillePair u v - liouvillePair v u

private theorem liouville_time_analytic {Φ : TimePhase → F1PhasePt} {x : TimePhase}
    (hΦ : AnalyticAt ℂ Φ x) (v : TimePhase) :
    AnalyticAt ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x := by
  have hv : AnalyticAt ℂ (fun z => fderiv ℂ Φ z v) x :=
    ((ContinuousLinearMap.apply ℂ F1PhasePt v).analyticAt _).comp hΦ.fderiv
  unfold liouvillePair
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    (((momCoord i).analyticAt _).comp hΦ).fun_mul (((baseCoord i).analyticAt _).comp hv)

private theorem liouville_pullback_exterior {Φ : TimePhase → F1PhasePt} {x : TimePhase}
    (hΦ : AnalyticAt ℂ Φ x) (u v : TimePhase) :
    fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x u -
        fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z u)) x v =
      liouvilleTwoForm (fderiv ℂ Φ x u) (fderiv ℂ Φ x v) := by
  let D := fderiv ℂ Φ x
  let D₂ := fderiv ℂ (fderiv ℂ Φ) x
  have hpair (w v : TimePhase) :
      fderiv ℂ (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) x w =
        liouvillePair (D w) (D v) + liouvillePair (Φ x) (D₂ w v) := by
    have hD := hΦ.differentiableAt.hasFDerivAt
    have hv := (ContinuousLinearMap.apply ℂ F1PhasePt v).hasFDerivAt.comp x
      hΦ.fderiv.differentiableAt.hasFDerivAt
    have hterms (i : Fin 3) := ((momCoord i).hasFDerivAt.comp x hD).mul
      ((baseCoord i).hasFDerivAt.comp x hv)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterms i)
    change HasFDerivAt (fun z => liouvillePair (Φ z) (fderiv ℂ Φ z v)) _ x at hsum
    rw [hsum.fderiv, liouvillePair, liouvillePair, ← Finset.sum_add_distrib]
    simp only [sum_apply, _root_.add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Φ x).2 i * (D₂ w v).1 i + (D v).1 i * (D w).2 i =
      (D w).2 i * (D v).1 i + (Φ x).2 i * (D₂ w v).1 i
    ring
  have hs : D₂ u v = D₂ v u :=
    hΦ.contDiffAt.isSymmSndFDerivAt_of_omega u v
  rw [hpair u v, hpair v u, hs, liouvilleTwoForm]
  ring

private theorem liouville_input_deriv (x u : TimePhase) (v : F1PhasePt) :
    fderiv ℂ (fun z : TimePhase => liouvillePair z.2 v) x u = liouvillePair u.2 v := by
  have hterms (i : Fin 3) := (((momCoord i).comp
    (ContinuousLinearMap.snd ℂ ℂ F1PhasePt)).hasFDerivAt (x := x)).mul_const (v.1 i)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterms i)
  change HasFDerivAt (fun z : TimePhase => liouvillePair z.2 v) _ x at hsum
  rw [hsum.fderiv, liouvillePair]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change (∑ i : Fin 3, v.1 i * u.2.2 i) = ∑ i : Fin 3, u.2.2 i * v.1 i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem S_9_7_finite_liouville_differentiation_v1_v1
    (hDeriv : T_9_7_jet_germ_differentiation_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_liouville_differentiation_v1 := by
  intro N Φ q θ ω J V H hΦ hFinite
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
  let e : TimePhase := (1, 0)
  let P := fun (u : TimePhase) x => liouvillePair (Φ x) (fderiv ℂ Φ x u)
  have hA (u : TimePhase) : AnalyticAt ℂ (P u) (0, q) := liouville_time_analytic hΦ u
  have hDad (u w : TimePhase) :
      AnalyticAt ℂ (fun ε => fderiv ℂ (P u) (ε, q) w) 0 :=
    (((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp (hA u).fderiv).comp_of_eq hLine rfl
  have hConst (v : F1PhasePt) : AnalyticAt ℂ (fun r => liouvillePair r v) q := by
    unfold liouvillePair
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      ((momCoord i).analyticAt q).fun_mul analyticAt_const
  have hDiffG (u v : F1PhasePt) :
      fderiv ℂ (fun r => liouvillePair r v) q u = liouvillePair u v := by
    have hS : HasFDerivAt (fun r : F1PhasePt => ((0 : ℂ), r))
        ((0 : F1PhasePt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ F1PhasePt)) q :=
      (hasFDerivAt_const 0 q).prodMk (hasFDerivAt_id q)
    have hD := (hConst v).comp (analyticAt_snd :
      AnalyticAt ℂ (fun p : TimePhase => p.2) (0, q))
    have hChain := (hD.differentiableAt.hasFDerivAt.comp q hS).fderiv
    change fderiv ℂ (fun r => liouvillePair r v) q = _ at hChain
    rw [hChain]
    exact liouville_input_deriv (0, q) (0, u) v
  have hD (v : F1PhasePt) :=
    hDeriv F1PhasePt N (P (0, v)) (fun r => liouvillePair r v) q (hA (0, v))
      (hConst v) (hFinite.mono fun _ hv => hv v)
  have hCong := hCal.1.2.1
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hExt (u v : TimePhase) :
      (fun ε => liouvilleTwoForm (fderiv ℂ Φ (ε, q) u) (fderiv ℂ Φ (ε, q) v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => fderiv ℂ (P v) (ε, q) u - fderiv ℂ (P u) (ε, q) v) := by
    filter_upwards [hLine.continuousAt.eventually hΦ.eventually_analyticAt] with ε hε
    exact (liouville_pullback_exterior hε u v).symm
  refine ⟨hA e, ?_⟩
  intro u v
  refine ⟨?_, ?_⟩
  · change jetTrunc (N + 1)
      (fun ε => liouvilleTwoForm (fderiv ℂ Φ (ε, q) (0, u)) (fderiv ℂ Φ (ε, q) (0, v))) =
        algebraMap ℂ (JetAlgebra (N + 1)) (θ u v - θ v u)
    rw [hCong _ (hExt (0, u) (0, v)), hSub _ (hDad (0, v) (0, u)) (hDad (0, u) (0, v)),
      (hD v).2 u, (hD u).2 v, hDiffG u v, hDiffG v u, map_sub]
    rfl
  · change jetTrunc N (fun ε => liouvilleTwoForm (fderiv ℂ Φ (ε, q) e)
      (fderiv ℂ Φ (ε, q) (0, v))) = -jetTrunc N (fun ε => fderiv ℂ (P e) (ε, q) (0, v))
    rw [hCong N (hExt e (0, v)), hSub N (hDad (0, v) e) (hDad e (0, v)), (hD v).1, zero_sub]

end ProjectiveTwistorEinsteinGerms.Cards

end
