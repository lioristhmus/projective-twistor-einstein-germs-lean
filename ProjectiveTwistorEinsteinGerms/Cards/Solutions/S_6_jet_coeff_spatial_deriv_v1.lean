module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_coeff_spatial_deriv_v1
    (hSpatial : T_6_amp_coeff_spatial_deriv) (hCoeff : T_6_jet_coeff_trunc_formula) :
    T_6_jet_coeff_spatial_deriv := by
  unfold T_6_jet_coeff_trunc_formula at hCoeff
  intro E _ _ _ U r F N hU hr hF
  obtain ⟨hAnalytic, hDeriv⟩ := hSpatial E U r F hU hr hF
  refine ⟨fun k => ?_, fun m x hx v k => ?_⟩
  · by_cases hk : k ≤ N
    · simp only [hCoeff, ite_eq_left hk]
      exact (hAnalytic k).differentiableOn
    · simp only [hCoeff, ite_eq_right hk]
      exact differentiableOn_const _
  · by_cases hk : k ≤ N
    · simpa only [hCoeff, ite_eq_left hk] using hDeriv k m x hx v
    · simp [hCoeff, hk]

end ProjectiveTwistorEinsteinGerms.Cards
