module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_coeff_clm_comp_v1 : T_6_jet_coeff_clm_comp := by
  unfold T_6_jet_coeff_clm_comp
  intro E _ _ _ F _ _ L f hf n
  have hcd : ContDiffAt ℂ n f 0 := hf.contDiffAt
  have h := L.iteratedFDeriv_comp_left hcd (i := n) le_rfl
  unfold ampTaylorCoeff
  rw [map_smul]
  congr 1
  show iteratedFDeriv ℂ n (L ∘ f) 0 (fun _ => 1) = L (iteratedFDeriv ℂ n f 0 (fun _ => 1))
  rw [h]
  rfl

end ProjectiveTwistorEinsteinGerms.Cards
