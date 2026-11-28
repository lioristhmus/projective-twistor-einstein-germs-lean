module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_jet_analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

theorem S_5_3_native_optical_column_v1.analyticAt_anglePartial (f : K5Dir → ℂ) (q : K5Dir) (hf : AnalyticAt ℂ f q)
    (a : Fin 2) : AnalyticAt ℂ (fun p => fderiv ℂ f p (Pi.single a 1)) q :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : K5Dir)).analyticAt _).comp hf.fderiv

theorem S_5_3_native_optical_column_v1.main (analyticAt_nativeOpticalJet : T_5_3_native_optical_jet_analytic) (f : K5Dir → ℂ) (q : K5Dir) (z : P9Pt)
    (hf : AnalyticAt ℂ f q) (passes : k5Jet1 f q = z) (a : Fin 2) :
    fderiv ℂ (k5Jet1 f) q (Pi.single a 1) = nativeOpticalE z a +
      ∑ b : Fin 2, nativeAngleHessian f q a b • nativeOpticalF z b := by
  let v : K5Dir := Pi.single a 1
  have jet := (analyticAt_nativeOpticalJet f q hf).differentiableAt
  let w := fderiv ℂ (k5Jet1 f) q v
  have coord (b : Fin 5) : w b = fderiv ℂ (fun p => k5Jet1 f p b) q v := by
    change fderiv ℂ (k5Jet1 f) q v b = _
    rw [fderiv_apply jet b]; rfl
  have h1 : w 1 = nativeAngleHessian f q a 0 := by
    exact coord 1
  have h2 : w 2 = v 0 := by
    rw [show w 2 = fderiv ℂ (fun y : K5Dir => y 0) q v from coord 2,
      (hasFDerivAt_apply (𝕜 := ℂ) 0 q).fderiv]; rfl
  have h3 : w 3 = -nativeAngleHessian f q a 1 := by
    let P := fun y => fderiv ℂ f y (Pi.single 1 1)
    have d : HasFDerivAt (fun y => -P y) (-(fderiv ℂ P q)) q :=
      (analyticAt_anglePartial f q hf 1).differentiableAt.hasFDerivAt.neg
    rw [show w 3 = fderiv ℂ (fun y => -P y) q v from coord 3,d.fderiv]; rfl
  have h4 : w 4 = v 1 := by
    rw [show w 4 = fderiv ℂ (fun y : K5Dir => y 1) q v from coord 4,
      (hasFDerivAt_apply (𝕜 := ℂ) 1 q).fderiv]; rfl
  have h0 : w 0 = -z 2 * nativeAngleHessian f q a 0 - z 3 * v 1 := by
    have dz2 : q 0 = z 2 := congrArg (fun p : P9Pt => p 2) passes
    have dz3 : -fderiv ℂ f q (Pi.single 1 1) = z 3 := congrArg (fun p : P9Pt => p 3) passes
    have d := hf.differentiableAt.hasFDerivAt.fun_sub
      ((hasFDerivAt_apply (𝕜 := ℂ) 0 q).fun_mul
        (analyticAt_anglePartial f q hf 0).differentiableAt.hasFDerivAt)
    rw [show w 0 = fderiv ℂ (fun p => f p - p 0 * fderiv ℂ f p (Pi.single 0 1)) q v from coord 0,d.fderiv]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply]
    have applyV : fderiv ℂ f q v = v 0 * fderiv ℂ f q (Pi.single 0 1) + v 1 * fderiv ℂ f q (Pi.single 1 1) := by
      have vector : v = v 0 • (Pi.single 0 1 : K5Dir) + v 1 • (Pi.single 1 1 : K5Dir) := by
        funext i
        fin_cases i <;> simp
      conv_lhs => rw [vector]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [applyV,← dz2,← dz3]
    unfold nativeAngleHessian
    ring
  change w = _
  funext l
  simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases a <;> fin_cases l <;>
    simp [nativeOpticalE,nativeOpticalF,h0,h1,h2,h3,h4,v] <;> ring

theorem S_5_3_native_optical_column_v1 (h1 : T_5_3_native_optical_jet_analytic) : T_5_3_native_optical_column :=
  @S_5_3_native_optical_column_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
