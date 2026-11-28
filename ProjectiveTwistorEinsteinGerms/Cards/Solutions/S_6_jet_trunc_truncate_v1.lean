module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_truncate_v1.truncate_mk {n m : ℕ} (h : n ≤ m) (p : Polynomial ℂ) :
    truncate h (AdjoinRoot.mk (vanishingPolynomial m) p) =
      AdjoinRoot.mk (vanishingPolynomial n) p := by
  have hr : truncate h (AdjoinRoot.root (vanishingPolynomial m)) =
      AdjoinRoot.root (vanishingPolynomial n) := truncate_parameter h
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, hr]

theorem S_6_jet_trunc_truncate_v1 : T_6_jet_trunc_truncate := by
  unfold T_6_jet_trunc_truncate
  intro n m h f
  unfold jetTrunc
  rw [S_6_jet_trunc_truncate_v1.truncate_mk, AdjoinRoot.mk_eq_mk, vanishingPolynomial,
    Polynomial.X_pow_dvd_iff]
  intro d hd
  have hdm : d < m + 1 := by omega
  rw [Polynomial.coeff_sub, jetTruncPoly, jetTruncPoly, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hd, hdm,
    ↓reduceIte, sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
