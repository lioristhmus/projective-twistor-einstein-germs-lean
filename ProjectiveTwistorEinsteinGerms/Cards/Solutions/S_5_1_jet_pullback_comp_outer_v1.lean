module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_tangent_along_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_jet_on_along_curve
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_composite_pullback_germ
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Group.Units.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_5_1_jet_pullback_comp_outer_v1.contactJetTrunc_eventuallyEq (N : ℕ) {a b : ℂ → ℂ} (same : a =ᶠ[𝓝 0] b) :
    jetTrunc N a = jetTrunc N b := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, same.iteratedDeriv_eq k]

theorem S_5_1_jet_pullback_comp_outer_v1.main (contactPointTangentAlong_analytic : T_5_1_point_tangent_along_analytic) (contactPointJetOn_along_curve : T_5_1_point_jet_on_along_curve) (contactPointComposite_pullback_germ : T_5_1_point_composite_pullback_germ)
    (N : ℕ) (F G : ℂ × P9Pt → P9Pt) (x : P9Pt) {U : Set P9Pt}
    (op : IsOpen U) (contactF : ContactPointJetOn N F U) (dst : G (0,x) ∈ U)
    (aG : AnalyticAt ℂ G (0,x)) (aF : AnalyticAt ℂ F (0,G (0,x))) :
    let H := fun p : ℂ × P9Pt => F (p.1,G p)
    let Y := fun ε => G (ε,x)
    let c := contactJetPullback N F Y (fun _ => Pi.single 0 1)
    IsUnit c ∧ ∀ v : P9Pt,
      contactJetPullback N H (fun _ => x) (fun _ => v) =
        c * contactJetPullback N G (fun _ => x) (fun _ => v) := by
  intro H Y c
  have analyticY : AnalyticAt ℂ Y 0 := aG.comp (f := fun ε => (ε,x)) (analyticAt_id.prod analyticAt_const)
  have moving := contactPointJetOn_along_curve N F op contactF Y analyticY dst aF
  refine ⟨moving.1,?_⟩
  intro v
  let W := fun ε => fderiv ℂ (fun z => G (ε,z)) x v
  have analyticW : AnalyticAt ℂ W 0 :=
    (contactPointTangentAlong_analytic G (fun _ => x) (fun _ => v) analyticAt_const analyticAt_const aG).comp
      (f := fun ε => (ε,0)) (analyticAt_id.prod analyticAt_const)
  have chain := contactPointComposite_pullback_germ F G (fun _ => x) (fun _ => v) analyticAt_const aG aF
  have equality : contactJetPullback N H (fun _ => x) (fun _ => v) = contactJetPullback N F Y W :=
    contactJetTrunc_eventuallyEq N chain
  exact equality.trans (moving.2 W analyticW)

theorem S_5_1_jet_pullback_comp_outer_v1 (h1 : T_5_1_point_tangent_along_analytic) (h2 : T_5_1_point_jet_on_along_curve) (h3 : T_5_1_point_composite_pullback_germ) : T_5_1_jet_pullback_comp_outer :=
  @S_5_1_jet_pullback_comp_outer_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
