module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_graph_conormal_kills_direction_derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter
open scoped Topology BigOperators

theorem S_5_2_graph_conormal_kills_direction_derivative_v1.angularPartial_total
    (f : MPt × K5Dir → ℂ) (p : MPt × K5Dir) (a : K5Dir)
    (hf : DifferentiableAt ℂ f p) :
    fderiv ℂ (fun v => f (p.1,v)) p.2 a = fderiv ℂ f p (0,a) := by
  have h := hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L a) h.fderiv

theorem S_5_2_graph_conormal_kills_direction_derivative_v1.spatialPartial_total
    (f : MPt × K5Dir → ℂ) (p : MPt × K5Dir) (a : MPt)
    (hf : DifferentiableAt ℂ f p) :
    fderiv ℂ (fun v => f (v,p.2)) p.1 a = fderiv ℂ f p (a,0) := by
  have h := hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℂ) p.1 p.2)
  exact congrArg (fun L : MPt →L[ℂ] ℂ => L a) h.fderiv

theorem S_5_2_graph_conormal_kills_direction_derivative_v1.graphKernel_components (f : MPt × K5Dir → ℂ) (q : K5Dir) (k : MPt)
    (diff : DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0)
    (zero : fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 k = 0) :
    fderiv ℂ (fun x => f (x,q)) 0 k = 0 ∧
    ∀ j : Fin 2, fderiv ℂ (fun x => fderiv ℂ (fun w => f (x,w)) q (Pi.single j 1)) 0 k = 0 := by
  have read (P : P9Pt →L[ℂ] ℂ) :
      fderiv ℂ (fun x => P (angularGraphJet f (x,q))) 0 k = 0 := by
    have h := P.hasFDerivAt.comp (0 : MPt) diff.hasFDerivAt
    rw [show (fun x => P (angularGraphJet f (x,q))) =
      P ∘ (fun x => angularGraphJet f (x,q)) by rfl, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply,zero,map_zero]
  let L : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 0 + q 0 • ContinuousLinearMap.proj 1
  have he : (fun x => L (angularGraphJet f (x,q))) = fun x => f (x,q) := by
    funext x
    simp [L,angularGraphJet,k5Jet1]
  refine ⟨he ▸ read L,?_⟩
  intro j
  fin_cases j
  · simpa [angularGraphJet,k5Jet1] using read (ContinuousLinearMap.proj 1)
  · simpa [angularGraphJet,k5Jet1,fderiv_neg] using read (-(ContinuousLinearMap.proj 3))

theorem S_5_2_graph_conormal_kills_direction_derivative_v1.main
    (f : MPt × K5Dir → ℂ) (k : K5Dir → MPt)
    (hf : AnalyticAt ℂ f (0,0)) (hk : DifferentiableAt ℂ k 0)
    (kernel : ∀ᶠ q : K5Dir in 𝓝 0,
      DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
        fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 (k q) = 0) :
    ∀ v : K5Dir, fderiv ℂ (fun x => f (x,0)) 0 (fderiv ℂ k 0 v) = 0 := by
  let B := fderiv ℂ (fderiv ℂ f) (0,0)
  have hk₀ := graphKernel_components f 0 (k 0) kernel.self_of_nhds.1 kernel.self_of_nhds.2
  have mix (j : Fin 2) : B (k 0,0) (0,Pi.single j 1) = 0 := by
    let a : K5Dir := Pi.single j 1
    have near : (fun x : MPt => fderiv ℂ (fun w => f (x,w)) 0 a) =ᶠ[𝓝 0]
        fun x => fderiv ℂ f (x,0) (0,a) := by
      have comp : Tendsto (fun x : MPt => (x, (0 : K5Dir))) (𝓝 0) (𝓝 (0,0)) :=
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) (0 : K5Dir)).continuousAt.tendsto
      filter_upwards [comp.eventually hf.eventually_analyticAt] with x hx
      exact angularPartial_total f (x,0) a hx.differentiableAt
    have dB := hf.fderiv.differentiableAt.hasFDerivAt.comp (0 : MPt)
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) (0 : K5Dir))
    have dTotal : HasFDerivAt (fun x : MPt => fderiv ℂ f (x,0) (0,a))
        ((ContinuousLinearMap.apply ℂ ℂ ((0 : MPt),a)).comp
          (B.comp (ContinuousLinearMap.inl ℂ MPt K5Dir))) 0 :=
      (ContinuousLinearMap.apply ℂ ℂ ((0 : MPt),a)).hasFDerivAt.comp (0 : MPt) dB
    have d := dTotal.congr_of_eventuallyEq near
    have same := congrArg (fun T : MPt →L[ℂ] ℂ => T (k 0)) d.fderiv
    change fderiv ℂ (fun x => fderiv ℂ (fun u => f (x,u)) 0 a) 0 (k 0) =
      B (k 0,0) (0,a) at same
    exact same.symm.trans (hk₀.2 j)
  have symm := second_derivative_symmetric_of_eventually
    (hf.eventually_analyticAt.mono fun p h => h.differentiableAt.hasFDerivAt)
    hf.fderiv.differentiableAt.hasFDerivAt
  have mixed (v : K5Dir) : B (0,v) (k 0,0) = 0 := by
    change fderiv ℂ (fderiv ℂ f) (0,0) (0,v) (k 0,0) = 0
    rw [symm (0,v) (k 0,0)]
    let L := (B (k 0,0)).comp (ContinuousLinearMap.inr ℂ MPt K5Dir)
    change L v = 0
    calc
      _ = L (∑ j : Fin 2, v j • Pi.single j 1) := congrArg L (pi_eq_sum_univ' v)
      _ = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [map_smul]
        change v j • B (k 0,0) (0,Pi.single j 1) = 0
        rw [mix,smul_zero]
  let H := fun q => fderiv ℂ f (0,q) (k q,0)
  have vanish : H =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
    have ins : Tendsto (fun q : K5Dir => ((0 : MPt),q)) (𝓝 0) (𝓝 (0,0)) :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : MPt) (0 : K5Dir)).continuousAt.tendsto
    filter_upwards [kernel,ins.eventually hf.eventually_analyticAt] with q h hq
    exact (spatialPartial_total f (0,q) (k q) hq.differentiableAt).symm.trans
      (graphKernel_components f q (k q) h.1 h.2).1
  have hA := hf.fderiv.differentiableAt.hasFDerivAt.comp (0 : K5Dir)
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : MPt) (0 : K5Dir))
  have hV := hk.hasFDerivAt.prodMk (hasFDerivAt_const (0 : K5Dir) (0 : K5Dir))
  have hH := hA.clm_apply hV
  have h0 := (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : K5Dir)).congr_of_eventuallyEq vanish
  intro v
  have eq := congrArg (fun L : K5Dir →L[ℂ] ℂ => L v) (hH.unique h0)
  change fderiv ℂ f (0,0) (fderiv ℂ k 0 v,0) + B (0,v) (k 0,0) = 0 at eq
  rw [mixed,add_zero] at eq
  exact (spatialPartial_total f (0,0) (fderiv ℂ k 0 v) hf.differentiableAt).trans eq

theorem S_5_2_graph_conormal_kills_direction_derivative_v1 : T_5_2_graph_conormal_kills_direction_derivative :=
  @S_5_2_graph_conormal_kills_direction_derivative_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
