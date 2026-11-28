module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_graph_jet_spatial_kernel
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

def S_5_2_graph_jet_spatial_kernel_v1.graphAngles : P9Pt →L[ℂ] K5Dir :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (if j = 0 then 2 else 4))

theorem S_5_2_graph_jet_spatial_kernel_v1.graphAngles_angularGraphJet (f : MPt × K5Dir → ℂ) (p : MPt × K5Dir) :
    graphAngles (angularGraphJet f p) = p.2 := by
  funext j
  fin_cases j <;> simp [graphAngles,angularGraphJet,k5Jet1]

theorem S_5_2_graph_jet_spatial_kernel_v1.main
    (f : MPt × K5Dir → ℂ) (X : MPt → MPt) (U : MPt × K5Dir → ℂ × ℂ)
    (w : MPt × (ℂ × ℂ) → P9Pt) (J : P9Pt → P9Pt) (q : K5Dir) (k : MPt)
    (x0 : X 0 = 0) (dX : HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0)
    (dU : DifferentiableAt ℂ U (0,q))
    (dw : DifferentiableAt ℂ w (0,U (0,q)))
    (dJ : DifferentiableAt ℂ J (w (0,U (0,q))))
    (graph : angularGraphJet f =ᶠ[𝓝 (0,q)] fun p => J (w (X p.1,U p)))
    (kernel : ∃ s : ℂ × ℂ, fderiv ℂ w (0,U (0,q)) (k,s) = 0) :
    DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
    fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 k = 0 ∧
    Function.Surjective (fderiv ℂ (fun v => U (0,v)) q) := by
  let A := (ContinuousLinearMap.fst ℂ MPt K5Dir).prod (fderiv ℂ U (0,q))
  have fstDerivative : HasFDerivAt (Prod.fst : MPt × K5Dir → MPt)
      (ContinuousLinearMap.fst ℂ MPt K5Dir) (0,q) := hasFDerivAt_fst
  have hx : HasFDerivAt (fun p : MPt × K5Dir => X p.1)
      (ContinuousLinearMap.fst ℂ MPt K5Dir) (0,q) := by
    simpa only [ContinuousLinearMap.id_comp,Function.comp_def] using
      dX.comp ((0 : MPt),q) fstDerivative
  have ha : HasFDerivAt (fun p : MPt × K5Dir => (X p.1,U p)) A (0,q) :=
    hx.prodMk dU.hasFDerivAt
  let D := (fderiv ℂ J (w (0,U (0,q)))).comp (fderiv ℂ w (0,U (0,q)))
  have dh : HasFDerivAt (J ∘ w) D (X 0,U (0,q)) := by
    rw [x0]
    exact dJ.hasFDerivAt.comp (0,U (0,q)) dw.hasFDerivAt
  have dRead : HasFDerivAt (fun p : MPt × K5Dir => J (w (X p.1,U p))) (D.comp A) (0,q) := by
    change HasFDerivAt ((J ∘ w) ∘ fun p => (X p.1,U p)) (D.comp A) (0,q)
    exact dh.comp (0,q) ha
  have dZ : HasFDerivAt (angularGraphJet f) (D.comp A) (0,q) :=
    dRead.congr_of_eventuallyEq graph
  have dProj : HasFDerivAt Prod.snd (graphAngles.comp (D.comp A)) ((0 : MPt),q) := by
    have h := graphAngles.hasFDerivAt.comp ((0 : MPt),q) dZ
    simpa only [Function.comp_def,graphAngles_angularGraphJet] using h
  have sndDerivative : HasFDerivAt (Prod.snd : MPt × K5Dir → K5Dir)
      (ContinuousLinearMap.snd ℂ MPt K5Dir) (0,q) := hasFDerivAt_snd
  have proj (v : MPt × K5Dir) : graphAngles (D (A v)) = v.2 :=
    congrArg (fun B : (MPt × K5Dir) →L[ℂ] K5Dir => B v)
      (dProj.unique sndDerivative)
  let L := fderiv ℂ (fun v => U (0,v)) q
  have angular (v : K5Dir) : fderiv ℂ U (0,q) (0,v) = L v := by
    have h := dU.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : MPt) q)
    exact (congrArg (fun B : K5Dir →L[ℂ] (ℂ × ℂ) => B v) h.fderiv).symm
  have inj : Function.Injective L := by
    intro v v' he
    have h : A (0,v) = A (0,v') := Prod.ext rfl ((angular v).trans (he.trans (angular v').symm))
    exact (proj (0,v)).symm.trans ((congrArg (fun p => graphAngles (D p)) h).trans (proj (0,v')))
  have dim : Module.finrank ℂ K5Dir = Module.finrank ℂ (ℂ × ℂ) := by
    simp [K5Dir,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  have surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) dim).mp inj
  obtain ⟨s₀,hs₀⟩ := kernel
  obtain ⟨s,hs⟩ := surj (s₀ - fderiv ℂ U (0,q) (k,0))
  have lift : A (k,s) = (k,s₀) := by
    refine Prod.ext ?_ ?_
    · rfl
    change fderiv ℂ U (0,q) (k,s) = s₀
    calc
      _ = fderiv ℂ U (0,q) ((k,0) + (0,s)) := by simp
      _ = fderiv ℂ U (0,q) (k,0) + fderiv ℂ U (0,q) (0,s) := map_add _ _ _
      _ = s₀ := by rw [angular,hs]; abel
  have killed : D (A (k,s)) = 0 := by
    rw [lift]
    change fderiv ℂ J (w (0,U (0,q))) (fderiv ℂ w (0,U (0,q)) (k,s₀)) = 0
    rw [hs₀,map_zero]
  have zero : s = 0 := by
    simpa only [killed,map_zero] using (proj (k,s)).symm
  have spatial := dZ.comp (0 : MPt) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q)
  refine ⟨spatial.differentiableAt,?_,surj⟩
  change fderiv ℂ (angularGraphJet f ∘ fun x => (x,q)) 0 k = 0
  rw [spatial.fderiv]
  change D (A (k,0)) = 0
  simpa only [zero] using killed

theorem S_5_2_graph_jet_spatial_kernel_v1 : T_5_2_graph_jet_spatial_kernel :=
  @S_5_2_graph_jet_spatial_kernel_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
