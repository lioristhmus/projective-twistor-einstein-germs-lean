module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_value_at_one

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_value_at_one_v1.degree_lt (N : ℕ) (f : ℂ → ℂ) :
    (jetTruncPoly N f).degree < (vanishingPolynomial N).degree := by
  have hv : (vanishingPolynomial N).degree = ((N + 1 : ℕ) : WithBot ℕ) := by
    simp [vanishingPolynomial]
  rw [hv]
  unfold jetTruncPoly
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro n hn
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le n _) ?_
  exact_mod_cast Finset.mem_range.mp hn

theorem S_6_jet_trunc_value_at_one_v1 : T_6_jet_trunc_value_at_one := by
  unfold T_6_jet_trunc_value_at_one
  intro N f
  have hmod : coefficientPolynomial N (jetTrunc N f) = jetTruncPoly N f := by
    unfold coefficientPolynomial jetTrunc
    rw [AdjoinRoot.modByMonicHom_mk]
    exact (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
      (S_6_jet_trunc_value_at_one_v1.degree_lt N f)
  unfold polynomialValueAtOne
  rw [hmod]
  unfold jetTruncPoly ampTaylorPoly
  simp [Polynomial.eval_finsetSum]

end ProjectiveTwistorEinsteinGerms.Cards
