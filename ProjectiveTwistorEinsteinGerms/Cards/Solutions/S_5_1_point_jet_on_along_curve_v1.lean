module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_jet_on_along_curve
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_tangent_along_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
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

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_5_1_point_jet_on_along_curve_v1.contactPointFormAlong_analytic (contactPointTangentAlong_analytic : T_5_1_point_tangent_along_analytic) (F : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt)
    (az : AnalyticAt ℂ Z 0) (av : AnalyticAt ℂ V 0) (aF : AnalyticAt ℂ F (0,Z 0)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => k5Alpha (F (p.1,Z p.2))
      (fderiv ℂ (fun y => F (p.1,y)) (Z p.2) (V p.2))) (0,0) := by
  let Y := fun p : ℂ × ℂ => F (p.1,Z p.2)
  let W := fun p : ℂ × ℂ => fderiv ℂ (fun y => F (p.1,y)) (Z p.2) (V p.2)
  have ay : AnalyticAt ℂ Y (0,0) := by
    change AnalyticAt ℂ (F ∘ fun p : ℂ × ℂ => (p.1,Z p.2)) (0,0)
    exact aF.comp (f := fun p : ℂ × ℂ => (p.1,Z p.2))
      (analyticAt_fst.prod (az.comp (f := fun p : ℂ × ℂ => p.2) (x := ((0,0) : ℂ × ℂ)) analyticAt_snd))
  have aw : AnalyticAt ℂ W (0,0) := contactPointTangentAlong_analytic F Z V az av aF
  exact (((analyticAt_pi_iff.mp aw) 0).fun_add
    (((analyticAt_pi_iff.mp ay) 2).fun_mul ((analyticAt_pi_iff.mp aw) 1))).fun_add
      (((analyticAt_pi_iff.mp ay) 3).fun_mul ((analyticAt_pi_iff.mp aw) 4))

theorem S_5_1_point_jet_on_along_curve_v1.main (contactPointTangentAlong_analytic : T_5_1_point_tangent_along_analytic) (outer : T_6_jet_multivariate_comp_outer) (coeff : T_6_jet_coeff_trunc_formula) (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (F : ℂ × P9Pt → P9Pt)
    {U : Set P9Pt} (op : IsOpen U) (fixed : ContactPointJetOn N F U)
    (Z : ℂ → P9Pt) (az : AnalyticAt ℂ Z 0) (zU : Z 0 ∈ U) (aF : AnalyticAt ℂ F (0,Z 0)) :
    let c := contactJetPullback N F Z (fun _ => Pi.single 0 1)
    IsUnit c ∧ ∀ (V : ℂ → P9Pt), AnalyticAt ℂ V 0 →
      contactJetPullback N F Z V = c * jetTrunc N (fun e => k5Alpha (Z e) (V e)) := by
  intro c
  let e₀ : ℂ → P9Pt := fun _ => Pi.single 0 1
  let A := fun (V : ℂ → P9Pt) (p : ℂ × ℂ) => k5Alpha (F (p.1,Z p.2))
    (fderiv ℂ (fun y => F (p.1,y)) (Z p.2) (V p.2))
  have body : residue N c = residue N (contactJetPullback N F (fun _ => Z 0) e₀) := by
    change residue N (jetTrunc N (fun t => A e₀ (t,t))) =
      residue N (jetTrunc N (fun t => A e₀ (t,0)))
    rw [res,res]
  have unit : IsUnit c := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N), ← residue_kernel]
    exact body.trans_ne ((fixed (Z 0) zU).1.map (residue N).toRingHom).ne_zero
  refine ⟨unit,?_⟩
  intro V av
  let s := fun t => k5Alpha (Z t) (V t)
  let B := fun p : ℂ × ℂ => A e₀ p * s p.2
  have aS : AnalyticAt ℂ s 0 :=
    (((analyticAt_pi_iff.mp av) 0).fun_add (((analyticAt_pi_iff.mp az) 2).fun_mul
      ((analyticAt_pi_iff.mp av) 1))).fun_add (((analyticAt_pi_iff.mp az) 3).fun_mul ((analyticAt_pi_iff.mp av) 4))
  have aA : AnalyticAt ℂ (A V) (0,0) := contactPointFormAlong_analytic contactPointTangentAlong_analytic F Z V az av aF
  have aReeb : AnalyticAt ℂ (A e₀) (0,0) := contactPointFormAlong_analytic contactPointTangentAlong_analytic F Z e₀ az analyticAt_const aF
  have liftS : AnalyticAt ℂ (fun p : ℂ × ℂ => s p.2) (0,0) :=
    AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × ℂ → ℂ)) aS (analyticAt_snd (p := ((0:ℂ),(0:ℂ)))) rfl
  have aB : AnalyticAt ℂ B (0,0) := aReeb.fun_mul liftS
  have diag : jetTrunc N (fun t => A V (t,t)) = jetTrunc N (fun t => B (t,t)) := by
    apply outer ℂ N (A V) B id analyticAt_id aA aB
    let vertical := fun t : ℂ => ((0:ℂ),t)
    have avp : AnalyticAt ℂ vertical 0 := analyticAt_const.prod analyticAt_id
    filter_upwards [az.continuousAt.tendsto.eventually (op.mem_nhds zU),
      avp.continuousAt.tendsto.eventually aReeb.eventually_analyticAt] with t ht art
    have reebAt : AnalyticAt ℂ (fun e => A e₀ (e,t)) 0 :=
      art.comp (f := fun e => (e,t)) (analyticAt_id.prod analyticAt_const)
    have same : jetTrunc N (fun e => A V (e,t)) = jetTrunc N (fun e => B (e,t)) := by
      change jetTrunc N (fun e => A V (e,t)) = jetTrunc N (fun e => A e₀ (e,t) * s t)
      rw [(ringJet N (fun e => A e₀ (e,t)) (fun _ => s t) reebAt analyticAt_const).2.1,
        (ringJet N (fun _ => (0:ℂ)) (fun _ => (0:ℂ)) analyticAt_const analyticAt_const).2.2 (s t)]
      exact (fixed (Z t) ht).2 (V t)
    intro m hm
    have ce := congrArg (fun w => jetCoeff N w m) same
    simpa only [coeff N _ m, hm, ↓reduceIte] using ce
  exact diag.trans ((ringJet N (fun t => A e₀ (t,t)) s
    (aReeb.comp (f := fun t => (t,t)) (analyticAt_id.prod analyticAt_id)) aS).2.1)

theorem S_5_1_point_jet_on_along_curve_v1 (h1 : T_5_1_point_tangent_along_analytic) (h2 : T_6_jet_multivariate_comp_outer) (h3 : T_6_jet_coeff_trunc_formula) (h4 : T_6_jet_trunc_residue) (h5 : T_6_jet_trunc_ring_hom) : T_5_1_point_jet_on_along_curve :=
  @S_5_1_point_jet_on_along_curve_v1.main h1 h2 h3 h4 h5

end ProjectiveTwistorEinsteinGerms.Cards
