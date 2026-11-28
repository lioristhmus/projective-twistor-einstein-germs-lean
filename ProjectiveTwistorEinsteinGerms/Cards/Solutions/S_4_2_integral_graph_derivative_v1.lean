module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_integral_graph_derivative
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter


theorem S_4_2_integral_graph_derivative_v1 : T_4_2_integral_graph_derivative := by
  intro g f θ u p hf ht ode coord
  let c := fun y => f (θ y)
  let k := fun y => deriv f (θ y)
  have hc : AnalyticAt ℂ c u := hf.comp ht
  have hk : AnalyticAt ℂ k u := hf.deriv.comp ht
  have dc : deriv c u = deriv θ u • k u := (hf.differentiableAt.hasDerivAt.scomp u ht.differentiableAt.hasDerivAt).deriv
  have proj : HasDerivAt (fun t => c t p) (deriv c u p) u :=
    (ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt u hc.differentiableAt.hasDerivAt
  have unit : deriv c u p = 1 := proj.unique ((hasDerivAt_id u).congr_of_eventuallyEq coord)
  have nonzero : deriv c u ≠ 0 := by
    intro hz
    exact one_ne_zero (unit.symm.trans (congrFun hz p))
  refine ⟨hc,hk,unit,nonzero,dc,?_⟩
  have dk : deriv k u = deriv θ u • (-christoffelAction g (c u) (k u) (k u)) :=
    (ode.scomp u ht.differentiableAt.hasDerivAt).deriv
  change deriv k u + christoffelAction g (c u) (deriv c u) (k u) = 0
  have lin (a : ℂ) (x v w : Point) : christoffelAction g x (a • v) w = a • christoffelAction g x v w := by
    funext i
    simp only [christoffelAction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dc,dk,lin,smul_neg,neg_add_cancel]
end ProjectiveTwistorEinsteinGerms.Cards
