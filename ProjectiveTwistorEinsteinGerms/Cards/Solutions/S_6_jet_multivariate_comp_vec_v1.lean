module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

theorem S_6_jet_multivariate_comp_vec_v1 (hComp : T_6_jet_multivariate_comp_congruent) :
    T_6_jet_multivariate_comp_vec := by
  intro ι κ _ _ N F G Y Z hY hZ hF hG hFG hj
  funext a
  exact hComp ι N (fun p => F p a) (fun p => G p a) Y Z hY hZ
    (analyticAt_pi_iff.mp hF a) (analyticAt_pi_iff.mp hG a)
    (hFG.mono fun _ eq => congrFun eq a) hj

end ProjectiveTwistorEinsteinGerms.Cards
