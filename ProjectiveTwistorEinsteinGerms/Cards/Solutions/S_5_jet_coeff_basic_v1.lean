module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The coefficient polynomial of a class is the remainder modulo `X^(N+1)`. -/
theorem S_5_jet_coeff_basic_v1.coeffPoly_mk (N : ℕ) (p : Polynomial ℂ) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) =
      p %ₘ vanishingPolynomial N := by
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]

/-- A polynomial of degree `≤ N` is its own coefficient polynomial. -/
theorem S_5_jet_coeff_basic_v1.coeffPoly_mk_small (N : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) = p := by
  rw [S_5_jet_coeff_basic_v1.coeffPoly_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact hp

/-- Low coefficients of the remainder modulo `X^(n+1)`. -/
theorem S_5_jet_coeff_basic_v1.mod_coeff_le (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : k ≤ n) :
    (p %ₘ vanishingPolynomial n).coeff k = p.coeff k := by
  have h := congrArg (fun q => Polynomial.coeff q k)
    (Polynomial.modByMonic_add_div p (vanishingPolynomial n))
  simp only [Polynomial.coeff_add, vanishingPolynomial, Polynomial.coeff_X_pow_mul'] at h
  have hk' : ¬ (n + 1 ≤ k) := by omega
  simpa only [hk', ite_false, add_zero, vanishingPolynomial] using h

/-- High coefficients of the remainder modulo `X^(n+1)` vanish. -/
theorem S_5_jet_coeff_basic_v1.mod_coeff_gt (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : n < k) :
    (p %ₘ vanishingPolynomial n).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt p (vanishingPolynomial_monic n)) ?_
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact_mod_cast hk

/-- Coefficients are read from the coefficient polynomial, which is `ℂ`-linear and is the
remainder modulo `X^(N+1)`. -/
theorem S_5_jet_coeff_basic_v1 : T_5_jet_coeff_basic := by
  intro N
  have hz : ∀ (a : JetAlgebra N) (k : ℕ), N < k → jetCoeff N a k = 0 := by
    intro a k hk
    unfold jetCoeff
    apply Polynomial.coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (coefficientPolynomial_degree_lt N a) ?_
    exact_mod_cast hk
  refine ⟨?_, ?_, hz, ?_, ?_, ?_⟩
  · intro a b k
    simp only [jetCoeff, map_add, Polynomial.coeff_add]
  · intro c a k
    simp only [jetCoeff, map_smul, Polynomial.coeff_smul, smul_eq_mul]
  · intro c k
    unfold jetCoeff
    have h : algebraMap ℂ (JetAlgebra N) c =
        AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.C c) := by
      rw [AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
    have hd : (Polynomial.C c).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos N)
    rw [h, S_5_jet_coeff_basic_v1.coeffPoly_mk_small N _ hd, Polynomial.coeff_C]
  · intro j k hj
    unfold jetCoeff
    have h : parameter N ^ j =
        AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.X ^ j) := by
      rw [map_pow, AdjoinRoot.mk_X]
      rfl
    have hd : (Polynomial.X ^ j : Polynomial ℂ).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast Nat.lt_succ_of_le hj
    rw [h, S_5_jet_coeff_basic_v1.coeffPoly_mk_small N _ hd, Polynomial.coeff_X_pow]
  · intro a b hab
    rw [← coefficientPolynomial_represents N a, ← coefficientPolynomial_represents N b]
    congr 1
    ext k
    by_cases hk : k ≤ N
    · exact hab k hk
    · have h1 := hz a k (by omega)
      have h2 := hz b k (by omega)
      unfold jetCoeff at h1 h2
      rw [h1, h2]

end ProjectiveTwistorEinsteinGerms.Cards
