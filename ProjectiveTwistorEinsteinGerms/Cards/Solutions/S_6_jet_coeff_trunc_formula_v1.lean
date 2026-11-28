module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_coeff_trunc_formula_v1 : T_6_jet_coeff_trunc_formula := by
  intro N f k
  have hDegree : (jetTruncPoly N f).degree < (vanishingPolynomial N).degree := by
    rw [vanishingPolynomial, Polynomial.degree_X_pow]
    unfold jetTruncPoly
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro n hn
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le n _) ?_
    exact_mod_cast Finset.mem_range.mp hn
  have hPoly : coefficientPolynomial N (jetTrunc N f) = jetTruncPoly N f := by
    unfold coefficientPolynomial jetTrunc
    rw [AdjoinRoot.modByMonicHom_mk]
    exact (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr hDegree
  rw [jetCoeff, hPoly, jetTruncPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

end ProjectiveTwistorEinsteinGerms.Cards
