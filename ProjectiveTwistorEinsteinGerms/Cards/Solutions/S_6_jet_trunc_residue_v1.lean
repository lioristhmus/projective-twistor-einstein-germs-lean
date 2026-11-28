module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_residue_v1 : T_6_jet_trunc_residue := by
  unfold T_6_jet_trunc_residue
  intro N f
  unfold jetTrunc
  rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero]
  unfold jetTruncPoly
  rw [Polynomial.finsetSum_coeff]
  simp [ampTaylorCoeff]

end ProjectiveTwistorEinsteinGerms.Cards
