module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The coefficient polynomial of a class is the remainder modulo `X^(N+1)`. -/
theorem S_5_jet_lift_v1.coeffPoly_mk (N : ℕ) (p : Polynomial ℂ) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) =
      p %ₘ vanishingPolynomial N := by
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]

/-- A polynomial of degree `≤ N` is its own coefficient polynomial. -/
theorem S_5_jet_lift_v1.coeffPoly_mk_small (N : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) = p := by
  rw [S_5_jet_lift_v1.coeffPoly_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact hp

/-- Low coefficients of the remainder modulo `X^(n+1)`. -/
theorem S_5_jet_lift_v1.mod_coeff_le (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : k ≤ n) :
    (p %ₘ vanishingPolynomial n).coeff k = p.coeff k := by
  have h := congrArg (fun q => Polynomial.coeff q k)
    (Polynomial.modByMonic_add_div p (vanishingPolynomial n))
  simp only [Polynomial.coeff_add, vanishingPolynomial, Polynomial.coeff_X_pow_mul'] at h
  have hk' : ¬ (n + 1 ≤ k) := by omega
  simpa only [hk', ite_false, add_zero, vanishingPolynomial] using h

/-- High coefficients of the remainder modulo `X^(n+1)` vanish. -/
theorem S_5_jet_lift_v1.mod_coeff_gt (n : ℕ) (p : Polynomial ℂ) (k : ℕ) (hk : n < k) :
    (p %ₘ vanishingPolynomial n).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt p (vanishingPolynomial_monic n)) ?_
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact_mod_cast hk

/-- `restriction ∘ jetCoeffLift = id`. -/
theorem S_5_jet_lift_v1.restr (N : ℕ) (a : JetAlgebra N) : restriction N (jetCoeffLift N a) = a := by
  unfold jetCoeffLift
  rw [truncate_mk]
  exact coefficientPolynomial_represents N a

/-- The lift has the same coefficients. -/
theorem S_5_jet_lift_v1.coeff (N : ℕ) (a : JetAlgebra N) (k : ℕ) :
    jetCoeff (N + 1) (jetCoeffLift N a) k = jetCoeff N a k := by
  unfold jetCoeff jetCoeffLift
  have hd : (coefficientPolynomial N a).degree < ((N + 1 + 1 : ℕ) : WithBot ℕ) :=
    lt_trans (coefficientPolynomial_degree_lt N a) (by exact_mod_cast Nat.lt_succ_self (N + 1))
  rw [S_5_jet_lift_v1.coeffPoly_mk_small (N + 1) _ hd]

/-- The lift is a section of the restriction, linear, with the same coefficients; the fibre and
the defect of multiplicativity lie in `J = ker restriction`. -/
theorem S_5_jet_lift_v1 : T_5_jet_lift := by
  intro N
  refine ⟨S_5_jet_lift_v1.restr N, S_5_jet_lift_v1.coeff N, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    unfold jetCoeffLift
    rw [map_add, map_add]
  · intro c a
    unfold jetCoeffLift
    rw [map_smul, Polynomial.smul_eq_C_mul, map_mul, AdjoinRoot.mk_C, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq]
  · intro a b
    constructor
    · intro hb
      have hmem : b - jetCoeffLift N a ∈ highestIdeal N := by
        rw [← restriction_kernel, RingHom.mem_ker, map_sub, hb, S_5_jet_lift_v1.restr, sub_self]
      obtain ⟨c, hc⟩ := (mem_highestIdeal_iff N _).mp hmem
      refine ⟨c, (sub_eq_iff_eq_add').mp hc, ?_⟩
      intro d hd
      have h2 : d • highestGenerator N = c • highestGenerator N := by
        rw [← hc, hd, add_sub_cancel_left]
      exact smul_left_injective ℂ (highestGenerator_ne_zero N) h2
    · rintro ⟨c, hc, -⟩
      rw [hc, map_add, map_smul, restriction_highestGenerator, smul_zero, add_zero,
        S_5_jet_lift_v1.restr]
  · intro a b
    rw [← restriction_kernel, RingHom.mem_ker, map_sub, map_mul, S_5_jet_lift_v1.restr, S_5_jet_lift_v1.restr,
      S_5_jet_lift_v1.restr, sub_self]
  · intro E _ _ U f hf k
    exact (hf k).congr (fun x _ => S_5_jet_lift_v1.coeff N (f x) k)

end ProjectiveTwistorEinsteinGerms.Cards
