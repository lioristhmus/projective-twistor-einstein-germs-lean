module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_varying_incidence_contact_covector_v1
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

theorem S_9_7_varying_incidence_contact_covector_v1_v1 :
    T_9_7_varying_incidence_contact_covector_v1 := by
  intro f X Q Z w hf hX hQ hZ hInc v
  let x := X w
  let q := Q w
  let DF := fderiv ℂ (fun p : MPt × K5Dir => f p.1 p.2) (x, q)
  let dZ := fderiv ℂ Z w v
  let dX := fderiv ℂ X w v
  let dQ := fderiv ℂ Q w v
  have hc (i : Fin 5) :
      HasFDerivAt (fun z => Z z i)
        ((ContinuousLinearMap.proj (R := ℂ) i).comp (fderiv ℂ Z w)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) i : P9Pt →L[ℂ] ℂ).hasFDerivAt).comp w hZ.hasFDerivAt
  have hcv (i : Fin 5) : fderiv ℂ (fun z => Z z i) w v = dZ i :=
    congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) (hc i).fderiv
  have hqv (i : Fin 2) : fderiv ℂ (fun z => Q z i) w v = dQ i :=
    congrArg (fun L : P9Pt →L[ℂ] ℂ => L v)
      (((ContinuousLinearMap.proj (R := ℂ) i : K5Dir →L[ℂ] ℂ).hasFDerivAt).comp w hQ.hasFDerivAt).fderiv
  have hAng (i : Fin 2) :
      DF (0, Pi.single i 1) = fderiv ℂ (f x) q (Pi.single i 1) := by
    have hslice : HasFDerivAt (fun t : K5Dir => (x, t))
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)) q :=
      (hasFDerivAt_const x q).prodMk (hasFDerivAt_id q)
    exact (congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single i 1))
      (hf.differentiableAt.hasFDerivAt.comp q hslice).fderiv).symm
  have hPos : DF (dX, 0) = fderiv ℂ (fun y => f y q) x dX := by
    have hslice : HasFDerivAt (fun y : MPt => (y, q))
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const q x)
    exact (congrArg (fun L : MPt →L[ℂ] ℂ => L dX)
      (hf.differentiableAt.hasFDerivAt.comp x hslice).fderiv).symm
  have hmem : w ∈ {z : P9Pt | Z z = k5Jet1 (f (X z)) (Q z)} := mem_of_mem_nhds hInc
  have hval : Z w = k5Jet1 (f (X w)) (Q w) := hmem
  have hC (y : P9Pt) (hy : Z y = k5Jet1 (f (X y)) (Q y)) :
      Z y 0 + Z y 2 * Z y 1 = f (X y) (Q y) := by
    rw [hy]
    simp [k5Jet1, Matrix.cons_val]
  have hS : (fun y => Z y 0 + Z y 2 * Z y 1) =ᶠ[𝓝 w] fun y => f (X y) (Q y) :=
    hInc.mono hC
  have hLeft := (hc 0).fun_add ((hc 2).fun_mul (hc 1))
  have hRight := hf.differentiableAt.hasFDerivAt.comp w (hX.hasFDerivAt.prodMk hQ.hasFDerivAt)
  have hChain := congrArg (fun L : P9Pt →L[ℂ] ℂ => L v)
    ((hLeft.congr_of_eventuallyEq hS.symm).unique hRight)
  change dZ 0 + (Z w 2 * dZ 1 + Z w 1 * dZ 2) = DF (dX, dQ) at hChain
  have h2 : (fun y => Z y 2) =ᶠ[𝓝 w] fun y => Q y 0 :=
    hInc.mono fun _ hy => congrFun hy 2
  have h4 : (fun y => Z y 4) =ᶠ[𝓝 w] fun y => Q y 1 :=
    hInc.mono fun _ hy => congrFun hy 4
  have hD2 : dZ 2 = dQ 0 := by rw [← hcv 2, h2.fderiv_eq, hqv]
  have hD4 : dZ 4 = dQ 1 := by rw [← hcv 4, h4.fderiv_eq, hqv]
  have h1 : Z w 1 = DF (0, Pi.single 0 1) := by
    rw [hAng, hval]
    rfl
  have h3 : Z w 3 = -DF (0, Pi.single 1 1) := by
    rw [hAng, hval]
    rfl
  have hsplit : (dX, dQ) =
      (dX, (0 : K5Dir)) + dQ 0 • ((0 : MPt), (Pi.single 0 1 : K5Dir)) +
        dQ 1 • ((0 : MPt), (Pi.single 1 1 : K5Dir)) := by
    apply Prod.ext
    · simp
    · funext a
      fin_cases a <;> simp
  have h3neg : DF (0, Pi.single 1 1) = -Z w 3 := by rw [h3, neg_neg]
  rw [hsplit, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← h1, h3neg, ← hD2, ← hD4, hPos] at hChain
  change dZ 0 + Z w 2 * dZ 1 + Z w 3 * dZ 4 =
    fderiv ℂ (fun y => f y q) x dX
  linear_combination hChain

end ProjectiveTwistorEinsteinGerms.Cards

end
