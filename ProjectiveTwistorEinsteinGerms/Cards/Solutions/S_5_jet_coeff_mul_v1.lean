module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The coefficient polynomial of a class is the remainder modulo `X^(N+1)`. -/
theorem S_5_jet_coeff_mul_v1.coeffPoly_mk (N : ℕ) (p : Polynomial ℂ) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) =
      p %ₘ vanishingPolynomial N := by
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]

/-- A polynomial of degree `≤ N` is its own coefficient polynomial. -/
theorem S_5_jet_coeff_mul_v1.coeffPoly_mk_small (N : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) = p := by
  rw [S_5_jet_coeff_mul_v1.coeffPoly_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact hp

/-- Low coefficients of the remainder modulo `X^(n+1)`. -/
theorem S_5_jet_coeff_mul_v1.mod_coeff_le (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : k ≤ n) :
    (p %ₘ vanishingPolynomial n).coeff k = p.coeff k := by
  have h := congrArg (fun q => Polynomial.coeff q k)
    (Polynomial.modByMonic_add_div p (vanishingPolynomial n))
  simp only [Polynomial.coeff_add, vanishingPolynomial, Polynomial.coeff_X_pow_mul'] at h
  have hk' : ¬ (n + 1 ≤ k) := by omega
  simpa only [hk', ite_false, add_zero, vanishingPolynomial] using h

/-- High coefficients of the remainder modulo `X^(n+1)` vanish. -/
theorem S_5_jet_coeff_mul_v1.mod_coeff_gt (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : n < k) :
    (p %ₘ vanishingPolynomial n).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt p (vanishingPolynomial_monic n)) ?_
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact_mod_cast hk

/-- `a b` is the class of the product of the coefficient polynomials; its low coefficients are
those of the product (`Polynomial.coeff_mul`). -/
theorem S_5_jet_coeff_mul_v1 : T_5_jet_coeff_mul := by
  intro N a b k hk
  unfold jetCoeff
  have hab : a * b = AdjoinRoot.mk (vanishingPolynomial N)
      (coefficientPolynomial N a * coefficientPolynomial N b) := by
    rw [map_mul, coefficientPolynomial_represents, coefficientPolynomial_represents]
  rw [hab, S_5_jet_coeff_mul_v1.coeffPoly_mk, S_5_jet_coeff_mul_v1.mod_coeff_le N _ k hk, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (coefficientPolynomial N a).coeff i * (coefficientPolynomial N b).coeff j) k

end ProjectiveTwistorEinsteinGerms.Cards
