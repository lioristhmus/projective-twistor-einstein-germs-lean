module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_eq_of_point_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_tangent_along_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_spatial_derivative_trunc_eq_of_point_germ
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_5_1_jet_pullback_eq_of_point_germ_v1.contactJetTrunc_eventuallyEq (N : ℕ) {a b : ℂ → ℂ} (same : a =ᶠ[𝓝 0] b) :
    jetTrunc N a = jetTrunc N b := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, same.iteratedDeriv_eq k]

theorem S_5_1_jet_pullback_eq_of_point_germ_v1.contactPointPullback_expansion (contactPointTangentAlong_analytic : T_5_1_point_tangent_along_analytic) (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (F : ℂ × P9Pt → P9Pt) (x v : P9Pt) (aF : AnalyticAt ℂ F (0,x)) :
    let Q := fun ε => F (ε,x)
    let R := fun ε => fderiv ℂ (fun z => F (ε,z)) x v
    contactJetPullback N F (fun _ => x) (fun _ => v) =
      jetTruncVec N R 0 + jetTruncVec N Q 2 * jetTruncVec N R 1 +
        jetTruncVec N Q 3 * jetTruncVec N R 4 := by
  intro Q R
  have aQ : AnalyticAt ℂ Q 0 := aF.comp (f := fun ε => (ε,x)) (analyticAt_id.prod analyticAt_const)
  have aT := contactPointTangentAlong_analytic F (fun _ => x) (fun _ => v)
    analyticAt_const analyticAt_const aF
  have aR : AnalyticAt ℂ R 0 := aT.comp (f := fun ε => (ε,0)) (analyticAt_id.prod analyticAt_const)
  have qa (d : Fin 5) := (analyticAt_pi_iff.mp aQ) d
  have ra (d : Fin 5) := (analyticAt_pi_iff.mp aR) d
  change jetTrunc N (fun ε => R ε 0 + Q ε 2 * R ε 1 + Q ε 3 * R ε 4) =
    jetTrunc N (fun ε => R ε 0) + jetTrunc N (fun ε => Q ε 2) * jetTrunc N (fun ε => R ε 1) +
      jetTrunc N (fun ε => Q ε 3) * jetTrunc N (fun ε => R ε 4)
  rw [(ringJet N _ _ ((ra 0).fun_add ((qa 2).fun_mul (ra 1))) ((qa 3).fun_mul (ra 4))).1,
    (ringJet N _ _ (ra 0) ((qa 2).fun_mul (ra 1))).1, (ringJet N _ _ (qa 2) (ra 1)).2.1,
    (ringJet N _ _ (qa 3) (ra 4)).2.1]

theorem S_5_1_jet_pullback_eq_of_point_germ_v1.contactPointTangentRow_trunc (N : ℕ) (F : ℂ × P9Pt → P9Pt) (x v : P9Pt)
    (aF : AnalyticAt ℂ F (0,x)) (d : Fin 5) :
    jetTrunc N (fun ε => fderiv ℂ (fun z => F (ε,z)) x v d) =
      jetTrunc N (fun ε => fderiv ℂ (fun z => F (ε,z) d) x v) := by
  apply contactJetTrunc_eventuallyEq
  have lineA : AnalyticAt ℂ (fun ε : ℂ => (ε,x)) 0 := analyticAt_id.prod analyticAt_const
  filter_upwards [lineA.continuousAt.tendsto.eventually aF.eventually_analyticAt] with ε hε
  have smooth : DifferentiableAt ℂ (fun z => F (ε,z)) x :=
    (hε.comp (f := fun z : P9Pt => (ε,z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  exact (congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) (fderiv_apply smooth d)).symm

theorem S_5_1_jet_pullback_eq_of_point_germ_v1.main (contactPointTangentAlong_analytic : T_5_1_point_tangent_along_analytic) (ringJet : T_6_jet_trunc_ring_hom) (contactSpatialDerivativeTrunc_eq_of_point_germ : T_5_1_spatial_derivative_trunc_eq_of_point_germ)
    (N : ℕ) (F G : ℂ × P9Pt → P9Pt) (x v : P9Pt)
    (aF : AnalyticAt ℂ F (0,x)) (aG : AnalyticAt ℂ G (0,x))
    (same : (fun z => jetTruncVec N (fun ε => F (ε,z))) =ᶠ[𝓝 x]
      (fun z => jetTruncVec N (fun ε => G (ε,z)))) :
    contactJetPullback N F (fun _ => x) (fun _ => v) =
      contactJetPullback N G (fun _ => x) (fun _ => v) := by
  have atPoint : jetTruncVec N (fun ε => F (ε,x)) = jetTruncVec N (fun ε => G (ε,x)) := same.self_of_nhds
  have atTangent : jetTruncVec N (fun ε => fderiv ℂ (fun z => F (ε,z)) x v) =
      jetTruncVec N (fun ε => fderiv ℂ (fun z => G (ε,z)) x v) := by
    funext d
    change jetTrunc N (fun ε => fderiv ℂ (fun z => F (ε,z)) x v d) =
      jetTrunc N (fun ε => fderiv ℂ (fun z => G (ε,z)) x v d)
    rw [contactPointTangentRow_trunc N F x v aF d, contactPointTangentRow_trunc N G x v aG d]
    exact contactSpatialDerivativeTrunc_eq_of_point_germ N (fun p => F p d) (fun p => G p d)
      x v ((analyticAt_pi_iff.mp aF) d) ((analyticAt_pi_iff.mp aG) d) (same.mono fun _ e => congrFun e d)
  rw [contactPointPullback_expansion contactPointTangentAlong_analytic ringJet N F x v aF,
    contactPointPullback_expansion contactPointTangentAlong_analytic ringJet N G x v aG]
  rw [atPoint, atTangent]

theorem S_5_1_jet_pullback_eq_of_point_germ_v1 (h1 : T_5_1_point_tangent_along_analytic) (h2 : T_6_jet_trunc_ring_hom) (h3 : T_5_1_spatial_derivative_trunc_eq_of_point_germ) : T_5_1_jet_pullback_eq_of_point_germ :=
  @S_5_1_jet_pullback_eq_of_point_germ_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
