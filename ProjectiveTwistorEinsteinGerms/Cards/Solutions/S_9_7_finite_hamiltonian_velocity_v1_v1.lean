module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_hamiltonian_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_liouville_differentiation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_liouville_separation_v1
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

private theorem phase_coordSum (L : F1PhasePt →L[ℂ] ℂ) (w : F1PhasePt) :
    L w = ∑ i : Fin 3,
      (w.1 i * L (Pi.single i 1, 0) + w.2 i * L (0, Pi.single i 1)) := by
  let b (i : Fin 3) : F1PhasePt := w.1 i • (Pi.single i 1, 0) + w.2 i • (0, Pi.single i 1)
  have hw : (∑ i : Fin 3, b i) = w := by
    apply Prod.ext
    · funext i
      change baseCoord i (∑ j : Fin 3, b j) = w.1 i
      rw [map_sum]
      simp [b, baseCoord, Pi.single_apply, mul_ite]
    · funext i
      change momCoord i (∑ j : Fin 3, b j) = w.2 i
      rw [map_sum]
      simp [b, momCoord, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change L (w.1 j • (Pi.single j 1, 0) + w.2 j • (0, Pi.single j 1)) = _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem fixedSlice (a : ℂ) (u : F1PhasePt) :
    HasFDerivAt (fun w : F1PhasePt => (a, w)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) u :=
  (hasFDerivAt_const a u).prodMk (hasFDerivAt_id u)

theorem S_9_7_finite_hamiltonian_velocity_v1_v1
    (hDiff : T_9_7_finite_liouville_differentiation_v1)
    (hSep : T_9_7_finite_liouville_separation_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_hamiltonian_velocity_v1 := by
  intro N Φ I q θ Hsrc H V X hΦ hI hLeft hRight hFinite
  let J := ContinuousLinearMap.inr ℂ ℂ F1PhasePt
  let L := fun ε : ℂ => (fderiv ℂ Φ (ε, q)).comp J
  let R := fun ε : ℂ => (fderiv ℂ I (ε, Φ (ε, q))).comp J
  let ω := fun (u v : F1PhasePt) => ∑ i : Fin 3, (u.2 i * v.1 i - v.2 i * u.1 i)
  let D := fun ε : ℂ => V ε - X ε
  have h0 : I (0, Φ (0, q)) = q := by
    have h : (0 : ℂ) ∈ {ε | (fun w => I (ε, Φ (ε, w))) =ᶠ[𝓝 q] id} := mem_of_mem_nhds hLeft
    have hq : q ∈ {w | I (0, Φ (0, w)) = id w} := mem_of_mem_nhds (show _ =ᶠ[𝓝 q] _ from h)
    exact hq
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
  have hΦline : AnalyticAt ℂ (fun ε : ℂ => Φ (ε, q)) 0 := hΦ.comp_of_eq hLine rfl
  have hMov : AnalyticAt ℂ (fun ε : ℂ => (ε, Φ (ε, q))) 0 := analyticAt_id.prod hΦline
  obtain ⟨hHsrc, hMixed⟩ := hDiff N Φ q hΦ hFinite
  have hH : AnalyticAt ℂ H (0, Φ (0, q)) :=
    hHsrc.comp_of_eq (analyticAt_fst.prod hI) (Prod.ext rfl h0)
  have hV : AnalyticAt ℂ V 0 :=
    (((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp
      hΦ.fderiv).comp_of_eq hLine rfl
  have hL : AnalyticAt ℂ L 0 :=
    ((ContinuousLinearMap.compL ℂ F1PhasePt TimePhase F1PhasePt).analyticAt_bilinear _).comp₂
      (hΦ.fderiv.comp_of_eq hLine rfl) analyticAt_const
  have hR : AnalyticAt ℂ R 0 :=
    ((ContinuousLinearMap.compL ℂ F1PhasePt TimePhase F1PhasePt).analyticAt_bilinear _).comp₂
      (hI.fderiv.comp_of_eq hMov rfl) analyticAt_const
  have hXA' (w : TimePhase) :
      AnalyticAt ℂ (fun ε => fderiv ℂ H (ε, Φ (ε, q)) w) 0 :=
    (((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hH.fderiv).comp_of_eq hMov rfl
  have hX : AnalyticAt ℂ X 0 :=
    (analyticAt_pi_iff.mpr fun i => hXA' (0, 0, Pi.single i 1)).prod
      (analyticAt_pi_iff.mpr fun i => (hXA' (0, Pi.single i 1, 0)).neg)
  have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (∀ v : F1PhasePt, L ε (R ε v) = v) ∧
      ∀ v : F1PhasePt, fderiv ℂ H (ε, Φ (ε, q)) (0, L ε v) =
        fderiv ℂ Hsrc (ε, q) (0, v) := by
    filter_upwards [hLeft, hRight, hLine.continuousAt.eventually hΦ.eventually_analyticAt,
      hMov.continuousAt.eventually hI.eventually_analyticAt,
      hLine.continuousAt.eventually hHsrc.eventually_analyticAt,
      hMov.continuousAt.eventually hH.eventually_analyticAt] with ε hE hF hΦε hIε hSε hHε
    have hValue : I (ε, Φ (ε, q)) = q := by
      have hM : q ∈ {w | I (ε, Φ (ε, w)) = id w} := mem_of_mem_nhds hE
      exact hM
    let w₀ := Φ (ε, q)
    have hPhi : HasFDerivAt (fun w => Φ (ε, w)) (L ε) q :=
      hΦε.differentiableAt.hasFDerivAt.comp q (fixedSlice ε q)
    have hInv : HasFDerivAt (fun w => I (ε, w)) (R ε) w₀ :=
      hIε.differentiableAt.hasFDerivAt.comp w₀ (fixedSlice ε w₀)
    refine ⟨?_, ?_⟩
    · have hPhi' : HasFDerivAt (fun w => Φ (ε, w)) (L ε) (I (ε, w₀)) := by
        rw [show I (ε, w₀) = q from hValue]
        exact hPhi
      have hC := hPhi'.comp w₀ hInv
      have hEq := (hC.congr_of_eventuallyEq hF.symm).unique (hasFDerivAt_id w₀)
      intro v
      exact congrArg (fun B : F1PhasePt →L[ℂ] F1PhasePt => B v) hEq
    · intro v
      have hPair : HasFDerivAt (fun w => (ε, Φ (ε, w)))
          ((0 : F1PhasePt →L[ℂ] ℂ).prod (L ε)) q :=
        (hasFDerivAt_const ε q).prodMk hPhi
      have hA := hHε.differentiableAt.hasFDerivAt.comp q hPair
      have hB := hSε.differentiableAt.hasFDerivAt.comp q (fixedSlice ε q)
      have hEq : (fun w => H (ε, Φ (ε, w))) =ᶠ[𝓝 q] (fun w => Hsrc (ε, w)) := by
        filter_upwards [hE] with w he
        change Hsrc (ε, I (ε, Φ (ε, w))) = Hsrc (ε, w)
        exact congrArg (fun w' : F1PhasePt => Hsrc (ε, w')) he
      have hEq' := (hA.congr_of_eventuallyEq hEq.symm).unique hB
      exact congrArg (fun B : F1PhasePt →L[ℂ] ℂ => B v) hEq'
  have hTest (ε : ℂ) (v : F1PhasePt) :
      ω (X ε) v = -fderiv ℂ H (ε, Φ (ε, q)) (0, v) := by
    let Q := (fderiv ℂ H (ε, Φ (ε, q))).comp J
    change ω (X ε) v = -Q v
    dsimp only [ω]
    rw [phase_coordSum Q v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (-(Q (Pi.single i 1, 0))) * v.1 i - v.2 i * Q (0, Pi.single i 1) = _
    ring
  have hForm (U W : ℂ → F1PhasePt) (hU : AnalyticAt ℂ U 0) (hW : AnalyticAt ℂ W 0) :
      AnalyticAt ℂ (fun ε => ω (U ε) (W ε)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      ((((momCoord i).analyticAt _).comp hU).fun_mul (((baseCoord i).analyticAt _).comp hW)).fun_sub
        ((((momCoord i).analyticAt _).comp hW).fun_mul (((baseCoord i).analyticAt _).comp hU))
  have hGrad (v : F1PhasePt) :
      AnalyticAt ℂ (fun ε => fderiv ℂ Hsrc (ε, q) (0, v)) 0 :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hHsrc.fderiv).comp_of_eq hLine rfl
  have hCong := hCal.1.2.1
  have hNeg := hCal.1.2.2.2.2.2.2.2.1
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hPair (v : F1PhasePt) : jetTrunc N (fun ε => ω (D ε) (L ε v)) = 0 := by
    have hLv : AnalyticAt ℂ (fun ε => L ε v) 0 :=
      ((ContinuousLinearMap.apply ℂ F1PhasePt v).analyticAt _).comp hL
    have hLin : (fun ε => ω (D ε) (L ε v)) =
        fun ε => ω (V ε) (L ε v) - ω (X ε) (L ε v) := by
      funext ε
      dsimp only [ω]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((V ε).2 i - (X ε).2 i) * (L ε v).1 i -
        (L ε v).2 i * ((V ε).1 i - (X ε).1 i) = _
      ring
    have hEqT : jetTrunc N (fun ε => ω (V ε) (L ε v)) =
        -jetTrunc N (fun ε => fderiv ℂ Hsrc (ε, q) (0, v)) := by
      have h := (hMixed (0 : F1PhasePt) v).2
      change jetTrunc N (fun ε => θ (V ε) (L ε v) - θ (L ε v) (V ε)) =
        -jetTrunc N (fun ε => fderiv ℂ Hsrc (ε, q) (0, v)) at h
      simpa only [ω, θ, Finset.sum_sub_distrib] using h
    have hEqX : (fun ε => ω (X ε) (L ε v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => -fderiv ℂ Hsrc (ε, q) (0, v)) := by
      filter_upwards [hNear] with ε he
      rw [hTest ε (L ε v), he.2 v]
    rw [hLin, hSub N (hForm V _ hV hLv) (hForm X _ hX hLv), hEqT, hCong N hEqX,
      hNeg N (hGrad v), sub_self]
  have hZero := hSep N D L R (hV.fun_sub hX) hL hR (hNear.mono fun _ h => h.1) hPair
  refine ⟨hH, ?_⟩
  intro i
  have h1 := (hZero i).1
  have h2 := (hZero i).2
  change jetTrunc N (fun ε => (V ε).1 i - (X ε).1 i) = 0 at h1
  change jetTrunc N (fun ε => (V ε).2 i - (X ε).2 i) = 0 at h2
  have hB {F : ℂ → F1PhasePt} (hF : AnalyticAt ℂ F 0) :
      AnalyticAt ℂ (fun ε => (F ε).1 i) 0 := ((baseCoord i).analyticAt _).comp hF
  have hM {F : ℂ → F1PhasePt} (hF : AnalyticAt ℂ F 0) :
      AnalyticAt ℂ (fun ε => (F ε).2 i) 0 := ((momCoord i).analyticAt _).comp hF
  rw [hSub N (hB hV) (hB hX)] at h1
  rw [hSub N (hM hV) (hM hX)] at h2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
