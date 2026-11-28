module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_jet_on_saved_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_eq_of_point_germ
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

theorem S_5_1_point_jet_on_saved_inverse_v1.contactJetPullback_identity (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (x v : P9Pt) :
    contactJetPullback N (Prod.snd : ℂ × P9Pt → P9Pt) (fun _ => x) (fun _ => v) =
      algebraMap ℂ (JetAlgebra N) (k5Alpha x v) := by
  change jetTrunc N (fun _ => k5Alpha x (fderiv ℂ id x v)) = _
  rw [fderiv_id]
  exact (ringJet N (fun _ => (0:ℂ)) (fun _ => (0:ℂ)) analyticAt_const analyticAt_const).2.2 _

theorem S_5_1_point_jet_on_saved_inverse_v1.main (ringJet : T_6_jet_trunc_ring_hom) (contactJetPullback_comp_outer : T_5_1_jet_pullback_comp_outer) (contactJetPullback_eq_of_point_germ : T_5_1_jet_pullback_eq_of_point_germ)
    (N : ℕ) (F G : ℂ × P9Pt → P9Pt) {U V : Set P9Pt}
    (op : IsOpen V) (contactF : ContactPointJetOn N F V)
    (domain : ∀ x ∈ U, G (0,x) ∈ V)
    (aG : ∀ x ∈ U, AnalyticAt ℂ G (0,x)) (aF : ∀ y ∈ V, AnalyticAt ℂ F (0,y))
    (inverse : ∀ x ∈ U, ∀ᶠ z in 𝓝 x,
      jetTruncVec N (fun ε => F (ε,G (ε,z))) = jetTruncVec N (fun _ => z)) :
    ContactPointJetOn N G U := by
  intro x xU
  let H := fun p : ℂ × P9Pt => F (p.1,G p)
  let I := fun p : ℂ × P9Pt => p.2
  let e : P9Pt := Pi.single 0 1
  let c := contactJetPullback N F (fun ε => G (ε,x)) (fun _ => e)
  let g := contactJetPullback N G (fun _ => x) (fun _ => e)
  have v := domain x xU
  have pull := contactJetPullback_comp_outer N F G x op contactF v (aG x xU) (aF _ v)
  have unit : IsUnit c := pull.1
  have analyticH : AnalyticAt ℂ H (0,x) := by
    change AnalyticAt ℂ (F ∘ fun p : ℂ × P9Pt => (p.1,G p)) (0,x)
    exact (aF _ v).comp (f := fun p : ℂ × P9Pt => (p.1,G p)) (analyticAt_fst.prod (aG x xU))
  have force (w : P9Pt) : c * contactJetPullback N G (fun _ => x) (fun _ => w) =
      algebraMap ℂ (JetAlgebra N) (k5Alpha x w) := by
    have same := contactJetPullback_eq_of_point_germ N H I x w
      analyticH analyticAt_snd (inverse x xU)
    exact (pull.2 w).symm.trans (same.trans (contactJetPullback_identity ringJet N x w))
  have prodOne : c * g = 1 := by
    have reeb : k5Alpha x e = 1 := by simp [k5Alpha,e]
    simpa only [reeb,map_one] using force e
  have unitG : IsUnit g := IsUnit.of_mul_eq_one_right c prodOne
  change IsUnit g ∧ ∀ w, contactJetPullback N G (fun _ => x) (fun _ => w) = g * algebraMap ℂ _ (k5Alpha x w)
  refine ⟨unitG,?_⟩
  intro w
  apply unit.mul_left_cancel
  rw [force w, ← mul_assoc,prodOne,one_mul]

theorem S_5_1_point_jet_on_saved_inverse_v1 (h1 : T_6_jet_trunc_ring_hom) (h2 : T_5_1_jet_pullback_comp_outer) (h3 : T_5_1_jet_pullback_eq_of_point_germ) : T_5_1_point_jet_on_saved_inverse :=
  @S_5_1_point_jet_on_saved_inverse_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
