module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_joint_readout_jets_after_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

theorem S_6_3_joint_readout_jets_after_composition_v1.main (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    {X ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι] [Fintype κ] (N : ℕ)
    (F G : ℂ × X → ι → ℂ) (J I : ℂ × (ι → ℂ) → κ → ℂ)
    (x : X) (w : ι → ℂ) (mark : F (0,x) = w)
    (aF : AnalyticAt ℂ F (0,x)) (aG : AnalyticAt ℂ G (0,x))
    (aJ : AnalyticAt ℂ J (0,w)) (aI : AnalyticAt ℂ I (0,w))
    (finiteHit : ∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => F (ε,p)) = jetTruncVec N (fun ε => G (ε,p)))
    (inverse : ∀ᶠ y in 𝓝 w, jetTruncVec N (fun ε => J (ε,y)) = jetTruncVec N (fun ε => I (ε,y))) :
    AnalyticAt ℂ (fun z : ℂ × X => J (z.1,F z)) (0,x) ∧
    AnalyticAt ℂ (fun z : ℂ × X => I (z.1,G z)) (0,x) ∧
    ∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => J (ε,F (ε,p))) =
      jetTruncVec N (fun ε => I (ε,G (ε,p))) := by
  let ins := fun p : X => ((0 : ℂ),p)
  let val := fun p : X => F (ins p)
  let target := fun p : X => ((0 : ℂ),val p)
  have insA : AnalyticAt ℂ ins x := analyticAt_const.prod analyticAt_id
  have resEq : G (0,x) = w := by
    funext j
    have h := congrFun finiteHit.self_of_nhds j
    exact (res N (fun ε => G (ε,x) j)).symm.trans
      ((congrArg (residue N) h.symm).trans
        ((res N (fun ε => F (ε,x) j)).trans (congrFun mark j)))
  have valA : AnalyticAt ℂ val x := aF.comp (f := ins) insA
  have valNear : Tendsto val (𝓝 x) (𝓝 w) := by simpa only [val,ins,mark] using valA.continuousAt.tendsto
  have targetNear : Tendsto target (𝓝 x) (𝓝 ((0 : ℂ),w)) :=
    tendsto_const_nhds.prodMk_nhds valNear
  have atF : AnalyticAt ℂ (fun z : ℂ × X => J (z.1,F z)) (0,x) :=
    AnalyticAt.comp_of_eq (g := J) (f := fun z : ℂ × X => (z.1,F z)) (x := ((0 : ℂ),x))
      aJ (analyticAt_fst.prod aF) (Prod.ext rfl mark)
  have atG : AnalyticAt ℂ (fun z : ℂ × X => I (z.1,G z)) (0,x) :=
    AnalyticAt.comp_of_eq (g := I) (f := fun z : ℂ × X => (z.1,G z)) (x := ((0 : ℂ),x))
      aI (analyticAt_fst.prod aG) (Prod.ext rfl resEq)
  refine ⟨atF,atG,?_⟩
  filter_upwards [finiteHit,insA.continuousAt.tendsto.eventually aF.eventually_analyticAt,
    insA.continuousAt.tendsto.eventually aG.eventually_analyticAt,
    targetNear.eventually aJ.eventually_analyticAt,targetNear.eventually aI.eventually_analyticAt,
    valNear.eventually inverse.eventually_nhds] with p hp h₁ h₂ j i eq
  have a (t : ℂ × X → ι → ℂ) (ht : AnalyticAt ℂ t (0,p)) :
      AnalyticAt ℂ (fun ε => t (ε,p)) 0 :=
    ht.comp (f := fun ε => (ε,p)) (analyticAt_id.prod analyticAt_const)
  exact comp ι κ N J I (fun ε => F (ε,p)) (fun ε => G (ε,p)) (a F h₁) (a G h₂) j i eq hp

theorem S_6_3_joint_readout_jets_after_composition_v1 (h1 : T_6_jet_multivariate_comp_vec) (h2 : T_6_jet_trunc_residue) : T_6_3_joint_readout_jets_after_composition :=
  @S_6_3_joint_readout_jets_after_composition_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
