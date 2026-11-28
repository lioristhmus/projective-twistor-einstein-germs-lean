module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

theorem S_6_jet_multivariate_comp_congruent_v1 (hInner : T_6_jet_multivariate_comp_inner)
    (hOuter : T_6_jet_multivariate_comp_outer) (hCoeff : T_6_jet_coeff_trunc_formula) :
    T_6_jet_multivariate_comp_congruent := by
  unfold T_6_jet_coeff_trunc_formula at hCoeff
  intro ι _ N F G Y Z hY hZ hF hG hFG hj
  refine (hOuter (ι → ℂ) N F G Y hY hF hG ?_).trans (hInner ι N G Y Z hY hZ hG hj)
  filter_upwards [hFG] with x hx k hk
  simpa only [hCoeff, ite_eq_left hk] using congrArg (fun a => jetCoeff N a k) hx

end ProjectiveTwistorEinsteinGerms.Cards
