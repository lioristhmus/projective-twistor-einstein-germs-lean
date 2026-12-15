module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_liouville_separation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped BigOperators Topology

private def basePart (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def momPart (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def yBasis (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)

private def pBasis (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private theorem phaseExpand (v : F1PhasePt) :
    (∑ i : Fin 3, (v.1 i • yBasis i + v.2 i • pBasis i)) = v := by
  apply Prod.ext
  · funext i
    change basePart i (∑ j : Fin 3, (v.1 j • yBasis j + v.2 j • pBasis j)) = v.1 i
    rw [map_sum]
    simp [basePart, yBasis, pBasis, Pi.single_apply, mul_ite]
  · funext i
    change momPart i (∑ j : Fin 3, (v.1 j • yBasis j + v.2 j • pBasis j)) = v.2 i
    rw [map_sum]
    simp [momPart, yBasis, pBasis, Pi.single_apply, mul_ite]

private def omegaCLM (u : F1PhasePt) : F1PhasePt →L[ℂ] ℂ :=
  ∑ i : Fin 3, (u.2 i • basePart i - u.1 i • momPart i)

private theorem omegaCLM_apply (u v : F1PhasePt) :
    omegaCLM u v = ∑ i : Fin 3, (u.2 i * v.1 i - v.2 i * u.1 i) := by
  unfold omegaCLM
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change u.2 i * v.1 i - u.1 i * v.2 i = _
  rw [mul_comm (u.1 i) (v.2 i)]

theorem S_9_7_finite_liouville_separation_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_liouville_separation_v1 := by
  intro N D L R ω hD hL hR hInv hPair
  have hBase {f : ℂ → F1PhasePt} (h : AnalyticAt ℂ f 0) (i : Fin 3) :
      AnalyticAt ℂ (fun ε => (f ε).1 i) 0 := ((basePart i).analyticAt _).comp h
  have hMom {f : ℂ → F1PhasePt} (h : AnalyticAt ℂ f 0) (i : Fin 3) :
      AnalyticAt ℂ (fun ε => (f ε).2 i) 0 := ((momPart i).analyticAt _).comp h
  have hEvalR (w : F1PhasePt) : AnalyticAt ℂ (fun ε => R ε w) 0 :=
    ((ContinuousLinearMap.apply ℂ F1PhasePt w).analyticAt _).comp hR
  have hArgA (w : F1PhasePt) : AnalyticAt ℂ (fun ε => ω (D ε) (L ε w)) 0 := by
    have hEvalL : AnalyticAt ℂ (fun ε => L ε w) 0 :=
      ((ContinuousLinearMap.apply ℂ F1PhasePt w).analyticAt _).comp hL
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      ((hMom hD i).fun_mul (hBase hEvalL i)).fun_sub ((hMom hEvalL i).fun_mul (hBase hD i))
  have hCong := hCal.1.2.1
  have hAdd := hCal.1.2.2.2.2.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hSum := hCal.1.2.2.2.2.2.2.2.2.2.1
  have hMain (w : F1PhasePt) : jetTrunc N (fun ε => ω (D ε) w) = 0 := by
    let f (i : Fin 3) (ε : ℂ) :=
      (R ε w).1 i * ω (D ε) (L ε (yBasis i)) + (R ε w).2 i * ω (D ε) (L ε (pBasis i))
    have hNear : (fun ε => ω (D ε) w) =ᶠ[𝓝 (0 : ℂ)] (fun ε => ∑ i : Fin 3, f i ε) := by
      filter_upwards [hInv] with ε hε
      rw [← hε w]
      have hz : ∀ v, ω (D ε) (L ε v) = ((omegaCLM (D ε)).comp (L ε)) v :=
        fun v => (omegaCLM_apply (D ε) (L ε v)).symm
      rw [hz, ← phaseExpand (R ε w), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_smul, map_smul, ← hz, ← hz]
      rfl
    have hFA (i : Fin 3) : AnalyticAt ℂ (f i) 0 :=
      ((hBase (hEvalR w) i).fun_mul (hArgA (yBasis i))).fun_add
        ((hMom (hEvalR w) i).fun_mul (hArgA (pBasis i)))
    rw [hCong N hNear, hSum N Finset.univ f (fun i _ => hFA i)]
    apply Finset.sum_eq_zero
    intro i _
    change jetTrunc N (fun ε =>
      (R ε w).1 i * ω (D ε) (L ε (yBasis i)) + (R ε w).2 i * ω (D ε) (L ε (pBasis i))) = 0
    rw [hAdd N ((hBase (hEvalR w) i).fun_mul (hArgA (yBasis i)))
      ((hMom (hEvalR w) i).fun_mul (hArgA (pBasis i))),
      hMul N (hBase (hEvalR w) i) (hArgA (yBasis i)),
      hMul N (hMom (hEvalR w) i) (hArgA (pBasis i)), hPair, hPair, mul_zero, mul_zero, zero_add]
  intro i
  have hy : (fun ε => ω (D ε) (yBasis i)) = fun ε => (D ε).2 i := by
    funext ε
    simp [ω, yBasis, Pi.single_apply, mul_ite]
  have hp : (fun ε => ω (D ε) (pBasis i)) = fun ε => -(D ε).1 i := by
    funext ε
    simp [ω, pBasis, Pi.single_apply, ite_mul]
  have ha := hMain (pBasis i)
  rw [hp, hCal.1.2.2.2.2.2.2.2.1 N (hBase hD i), neg_eq_zero] at ha
  exact ⟨ha, hy ▸ hMain (yBasis i)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
