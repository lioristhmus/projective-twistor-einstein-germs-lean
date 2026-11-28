module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cauchy_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_3_cauchy_tail_v1 (hcoef : T_6_3_taylor_coeff_bound)
    (hsum : T_6_3_taylor_hasSum) (hgeo : T_6_3_geometric_tail) : T_6_3_cauchy_tail := by
  unfold T_6_3_taylor_coeff_bound at hcoef
  unfold T_6_3_taylor_hasSum at hsum
  unfold T_6_3_geometric_tail at hgeo
  unfold T_6_3_cauchy_tail
  intro E _ _ _ Y Tc Tstar M h1 h2 hd hc hb
  have hTs : 0 < Tstar := lt_trans zero_lt_one h1
  have hTc : 0 < Tc := lt_trans hTs h2
  have hS : HasSum (fun n => ampTaylorCoeff Y n) (Y 1) := by
    have h := hsum E Y Tc 1 hd (by rw [norm_one]; exact lt_trans h1 h2)
    simpa only [one_pow, one_smul] using h
  refine ⟨hS, fun N => ?_⟩
  have hM : 0 ≤ M :=
    le_trans (norm_nonneg _) (hb (Tc : ℂ) (Complex.norm_of_nonneg hTc.le))
  have hbd : ∀ n : ℕ, ‖ampTaylorCoeff Y n‖ ≤ M * Tstar⁻¹ ^ n := by
    intro n
    have hp : Tstar ^ n ≤ Tc ^ n := pow_le_pow_left₀ hTs.le h2.le n
    calc ‖ampTaylorCoeff Y n‖ ≤ M / Tc ^ n := hcoef E Y Tc M hTc hd hc hb n
      _ ≤ M / Tstar ^ n := div_le_div_of_nonneg_left hM (pow_pos hTs n) hp
      _ = M * Tstar⁻¹ ^ n := by rw [inv_pow, div_eq_mul_inv]
  have h := hgeo E (fun n => ampTaylorCoeff Y n) (Y 1) M Tstar⁻¹
    (inv_nonneg.mpr hTs.le) (inv_lt_one_of_one_lt₀ h1) hS hbd N
  have hpoly : ampTaylorPoly Y N 1 = ∑ n ∈ Finset.range (N + 1), ampTaylorCoeff Y n := by
    unfold ampTaylorPoly
    simp only [one_pow, one_smul]
  rw [hpoly]
  rw [inv_pow] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards
