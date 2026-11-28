module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorConvergence
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorInvariance

open Finset Filter BivariateScalarTaylor ActualScalarCharacteristicField CharacteristicInverseDomain
open scoped BigOperators Topology

def homogeneousPolynomial (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ range (n+1), Polynomial.monomial k (homogeneousCoefficient p n k)

theorem homogeneousPolynomial_coeff (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n k : ℕ) (hk : k ≤ n) :
    (homogeneousPolynomial p n).coeff k = homogeneousCoefficient p n k := by
  simp [homogeneousPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,
    mem_range,Nat.lt_succ_of_le hk]

theorem homogeneousPolynomial_eval (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) (x : ℂ) :
    (homogeneousPolynomial p n).eval x = p n (fun _ => (x,1)) := by
  have h := homogeneous_expansion p n x 1
  simp only [one_pow,mul_one] at h
  rw [homogeneousPolynomial,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [h]
  apply sum_congr rfl
  intro k hk
  rw [coefficient_on_diagonal p n k (Nat.le_of_lt_succ (mem_range.mp hk))]

/-- The ordinary coefficients depend only on diagonal homogeneous polynomials,not on a chosen unsymmetrized representative. -/
theorem coefficient_eq_of_diagonal (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (h : ∀ n u, p n (fun _ => u) = q n (fun _ => u)) (k r : ℕ) :
    coefficient p k r = coefficient q k r := by
  have he : homogeneousPolynomial p (k+r) = homogeneousPolynomial q (k+r) := by
    apply Polynomial.funext
    intro x
    rw [homogeneousPolynomial_eval,homogeneousPolynomial_eval]
    exact h (k+r) (x,1)
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff k) he
  rw [homogeneousPolynomial_coeff p (k+r) k (by omega),
    homogeneousPolynomial_coeff q (k+r) k (by omega)] at hc
  exact hc

theorem coefficient_eq_of_same_function (f : PhaseSpace → ℂ) (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (x : PhaseSpace) (hp : HasFPowerSeriesAt f p x) (hq : HasFPowerSeriesAt f q x) (k r : ℕ) :
    coefficient p k r = coefficient q k r := by
  have hz : HasFPowerSeriesAt 0 (p-q) x := by simpa only [sub_self] using hp.sub hq
  apply coefficient_eq_of_diagonal p q
  intro n u
  have h := hz.apply_eq_zero n u
  simpa only [FormalMultilinearSeries.sub_apply,sub_apply,sub_eq_zero] using h

theorem coefficient_eq_of_eventuallyEq (f g : PhaseSpace → ℂ)
    (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ) (x : PhaseSpace)
    (hp : HasFPowerSeriesAt f p x) (hq : HasFPowerSeriesAt g q x) (heq : f =ᶠ[𝓝 x] g) (k r : ℕ) :
    coefficient p k r = coefficient q k r :=
  coefficient_eq_of_same_function g p q x (hp.congr heq) hq k r

theorem coefficient_add (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ) (k r : ℕ) :
    coefficient (p+q) k r = coefficient p k r+coefficient q k r := by
  simp only [coefficient,homogeneousCoefficient,FormalMultilinearSeries.add_apply,add_apply,
    sum_add_distrib]

theorem coefficient_smul (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (a : ℂ) (k r : ℕ) :
    coefficient (a • p) k r = a*coefficient p k r := by
  simp only [coefficient,homogeneousCoefficient,FormalMultilinearSeries.smul_apply,smul_apply,
    smul_eq_mul,mul_sum]

theorem coefficient_zero (k r : ℕ) : coefficient (0 : FormalMultilinearSeries ℂ PhaseSpace ℂ) k r = 0 := by
  simp [coefficient,homogeneousCoefficient]

theorem coefficient_zero_time (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (r : ℕ) :
    coefficient p 0 r = p r (fun _ => ((0,1) : PhaseSpace)) := by
  rw [coefficient,Nat.zero_add,homogeneousCoefficient,powersetCard_zero,sum_singleton]
  have hi : binaryInput (∅ : Finset (Fin r)) = (fun _ => ((0,1) : PhaseSpace)) := by
    funext i
    simp [binaryInput]
  rw [hi]

theorem actualCoefficient_eq_any_actual_series (A M R : ℝ)
    (q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hq : HasFPowerSeriesAt (scalarSolution A M R) q ((0,0) : PhaseSpace)) (k r : ℕ) :
    actualCoefficient A M R k r = coefficient q k r :=
  coefficient_eq_of_same_function (scalarSolution A M R) (actualSeries A M R) q (0,0)
    (hasFPowerSeries_actualSeries A M R) hq k r

end ProjectiveTwistorEinsteinGerms.BivariateTaylorInvariance
