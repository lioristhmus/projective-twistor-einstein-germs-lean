module

public import ProjectiveTwistorEinsteinGerms.Algebra.MaximalRealForm
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Independence of the actual coherent-record monomials

Complex conjugation is imposed only at evaluation. The corresponding formal
variables remain independent, so maximal-real-form vanishing detects every
coefficient without binomial renormalization.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoherentMonomials

open scoped BigOperators ComplexConjugate

abbrev Coordinate (n m : ℕ) := Fin (n + 1) × Fin (m + 1)

def exponent (n m : ℕ) (k : Coordinate n m) : MaximalRealForm.Variables Unit →₀ ℕ :=
  Finsupp.single (.inr (false, ())) k.1.val + Finsupp.single (.inr (true, ())) k.2.val

theorem exponent_injective (n m : ℕ) : Function.Injective (exponent n m) := by
  intro a b h
  have h0 := congrArg (fun d : MaximalRealForm.Variables Unit →₀ ℕ => d (.inr (false, ()))) h
  have h1 := congrArg (fun d : MaximalRealForm.Variables Unit →₀ ℕ => d (.inr (true, ()))) h
  simp [exponent] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def monomial (n m : ℕ) (k : Coordinate n m) : MaximalRealForm.Polynomial Unit :=
  MvPolynomial.X (.inr (false, ())) ^ k.1.val *
    MvPolynomial.X (.inr (true, ())) ^ k.2.val

theorem monomial_eq_basis (n m : ℕ) (k : Coordinate n m) :
    monomial n m k = MvPolynomial.monomial (exponent n m k) (1 : ℂ) := by
  simp only [monomial, exponent, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

theorem linearIndependent_monomial (n m : ℕ) : LinearIndependent ℂ (monomial n m) := by
  have hi := (MvPolynomial.basisMonomials (MaximalRealForm.Variables Unit) ℂ).linearIndependent.comp
    (exponent n m) (exponent_injective n m)
  simpa only [Function.comp_def, MvPolynomial.coe_basisMonomials, ← monomial_eq_basis] using hi

def value (n m : ℕ) (k : Coordinate n m) (z : ℂ) : ℂ :=
  z ^ k.1.val * (conj z) ^ k.2.val

theorem evaluate_monomial (n m : ℕ) (k : Coordinate n m) (t : ℝ) (z : Unit → ℂ) :
    MvPolynomial.aeval (MaximalRealForm.realFormPoint t z) (monomial n m k) =
      value n m k (z ()) := by
  simp [monomial, MaximalRealForm.realFormPoint, value]

theorem linearIndependent_value (n m : ℕ) : LinearIndependent ℂ (value n m) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hp : (∑ k, c k • monomial n m k) = 0 := by
    apply MaximalRealForm.eq_zero_of_realForm
    intro t z
    have he := congrFun hc (z ())
    simpa only [map_sum, map_smul, evaluate_monomial, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] using he
  exact Fintype.linearIndependent_iff.mp (linearIndependent_monomial n m) c hp

end ProjectiveTwistorEinsteinGerms.CoherentMonomials
