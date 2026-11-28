module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_congr
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

def S_5_3_native_hessian_congr_v1.fixedPartial {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (v : P) (F : P → ℂ) (p : P) : ℂ := fderiv ℂ F p v

theorem S_5_3_native_hessian_congr_v1.main {F G : K5Dir → ℂ} {q : K5Dir}
    (e : F =ᶠ[𝓝 q] G) (a b : Fin 2) : nativeAngleHessian F q a b = nativeAngleHessian G q a b := by
  have first : fixedPartial (Pi.single b 1) F =ᶠ[𝓝 q] fixedPartial (Pi.single b 1) G :=
    (eventually_eventually_nhds.mpr e).mono fun _ eq =>
      congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single b 1))
        (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) eq)
  exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single a 1)) first.fderiv_eq

theorem S_5_3_native_hessian_congr_v1 : T_5_3_native_hessian_congr :=
  @S_5_3_native_hessian_congr_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
