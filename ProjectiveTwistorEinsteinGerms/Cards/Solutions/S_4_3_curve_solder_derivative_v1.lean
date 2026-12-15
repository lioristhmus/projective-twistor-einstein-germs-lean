module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_curve_solder_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_curve_solder_derivative_v1 (hθ : T_4_3_ray_theta_linear) :
    T_4_3_curve_solder_derivative := by
  intro A ξ γ V d s hγ hV hdiff
  let θ := rayTheta A ξ
  have hfix (u : MPt) : HasDerivAt (fun t => θ (γ t) u)
      (fderiv ℂ (fun x => θ x u) (γ s) (V s)) s :=
    (hdiff u).hasFDerivAt.comp_hasDerivAt s hγ
  have h := (hfix (V s)).add (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => ((hasDerivAt_pi.mp (hV.sub_const (V s))) k).smul (hfix (Pi.single k 1))))
  simp only [sub_self, Pi.zero_apply, zero_smul, zero_add] at h
  rw [← (hθ A ξ (γ s) d 0 0).2.2] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  change θ (γ r) (V r) = θ (γ r) (V s) + ∑ k, (V r - V s) k • θ (γ r) (Pi.single k 1)
  rw [← (hθ A ξ (γ r) (V r - V s) 0 0).2.2, ← (hθ A ξ (γ r) (V s) (V r - V s) 0).1]
  congr 1
  abel

end ProjectiveTwistorEinsteinGerms.Cards
