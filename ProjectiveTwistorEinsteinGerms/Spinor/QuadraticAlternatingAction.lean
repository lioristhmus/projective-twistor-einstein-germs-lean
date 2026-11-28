module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinPolynomialAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.QuadraticAlternatingAction

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open SingleSpinPolynomialAction TwoSpinPolynomialAction BiTensorDiagonal BiTensorDifferentiation
open TensorSlotDiagonal ActualTensorSlotDiagonal NormalizedLowerProduct
open scoped BigOperators

def raised {R : Type*} [CommRing R] [Algebra ℂ R]
    (S : SpinIndex → SpinIndex → R) : Matrix SpinIndex SpinIndex R :=
  fun i j => ∑ d : SpinIndex, algebraMap ℂ R (epsilonUpper i d) * S j d

def linear {R : Type*} [CommRing R] (S : SpinIndex → SpinIndex → R) (c : SpinIndex) :
    MvPolynomial SpinIndex R := ∑ j : SpinIndex, C (S j c) * X j

def quadratic (S : SpinIndex → SpinIndex → ℂ) : Poly :=
  ∑ i : SpinIndex, ∑ j : SpinIndex, C (S i j) * X i * X j

/-- The original column-input convention reverses the first-to-second edge. -/
theorem action_raised {R : Type*} [CommRing R] [Algebra ℂ R]
    (S : SpinIndex → SpinIndex → R) (P : MvPolynomial SpinIndex R) :
    polynomialAction (raised S) P =
      -(∑ c : SpinIndex, ∑ d : SpinIndex,
        C (algebraMap ℂ R (epsilonUpper c d)) * linear S c * pderiv d P) := by
  simp [polynomialAction, raised, linear, Fin.sum_univ_two, epsilonUpper,
    epsilonLower, Derivation.smul_apply]
  ring

theorem normalized_quadratic (S : SpinIndex → SpinIndex → ℂ)
    (hS : ∀ i j, S i j = S j i) (c : SpinIndex) :
    normalized 2 [c] (quadratic S) = linear S c := by
  have hs := hS 1 0
  have hd : pderiv c (quadratic S) = (2 : ℂ) • linear S c := by
    fin_cases c <;>
      norm_num [quadratic, linear, Fin.sum_univ_two, hs, ← C_mul'] <;>
        simp only [map_ofNat] <;> ring
  norm_num [normalized, wordDerivative, hd, smul_smul]

def leftPartial (d : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  liftCoefficients (pderiv d).toLinearMap

theorem leftPartial_coeff (d : SpinIndex) (P : BiPoly) (e : SpinIndex →₀ ℕ) :
    (leftPartial d P).coeff e = pderiv d (P.coeff e) := rfl

theorem complex_smul (z : ℂ) (P : BiPoly) : z • P = C (C z) * P := by
  apply MvPolynomial.ext
  intro e
  simp [← C_mul']

theorem left_action_raised (S : SpinIndex → SpinIndex → ℂ) (P : BiPoly) :
    leftPolynomialAction (raised S) P =
      -(∑ c : SpinIndex, ∑ d : SpinIndex,
        epsilonUpper c d • (C (linear S c) * leftPartial d P)) := by
  apply MvPolynomial.ext
  intro e
  simpa [leftPolynomialAction, liftCoefficients_coeff, coeff_neg, coeff_sum,
    coeff_smul, coeff_C_mul, leftPartial_coeff, ← C_mul', smul_mul_assoc, mul_assoc] using
    action_raised S (P.coeff e)

theorem raised_C (S : SpinIndex → SpinIndex → ℂ) :
    (fun i j => C (raised S i j) : Matrix SpinIndex SpinIndex Poly) =
      raised (fun i j => C (S i j) : Matrix SpinIndex SpinIndex Poly) := by
  funext i j
  simp [raised]

theorem right_action_raised (S : SpinIndex → SpinIndex → ℂ) (P : BiPoly) :
    rightPolynomialAction (raised S) P =
      -(∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (linear (fun i j => C (S i j) : Matrix SpinIndex SpinIndex Poly) c * pderiv d P)) := by
  change polynomialAction (fun i j => C (raised S i j) : Matrix SpinIndex SpinIndex Poly) P = _
  rw [raised_C, action_raised]
  simp [complex_smul, mul_assoc, MvPolynomial.algebraMap_eq]

theorem leftPartial_normalized (n : ℕ) (hn : n ≠ 0) (d : SpinIndex) (P : BiPoly) :
    leftPartial d P = (n : ℂ) • leftNormalized n [d] P := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply MvPolynomial.ext
  intro e
  simp [leftPartial_coeff, leftNormalized_coeff, normalized, wordDerivative,
    smul_smul, hc]

theorem rightPartial_normalized (n : ℕ) (hn : n ≠ 0) (d : SpinIndex) (P : BiPoly) :
    pderiv d P = (n : ℂ) • rightNormalized n [d] P := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp [rightNormalized, rightWordDerivative, smul_smul, hc]

/-- Each literal target slot contributes; the normalized edge removes the
target-degree factor exactly once, without identifying the two spin factors. -/
theorem left_action_normalized (S : SpinIndex → SpinIndex → ℂ) (n : ℕ) (hn : n ≠ 0)
    (P : BiPoly) :
    leftPolynomialAction (raised S) P =
      -(n : ℂ) • (∑ c : SpinIndex, ∑ d : SpinIndex,
        epsilonUpper c d • (C (linear S c) * leftNormalized n [d] P)) := by
  rw [left_action_raised]
  simp_rw [leftPartial_normalized n hn]
  simp only [mul_smul_comm, smul_comm (epsilonUpper _ _) (n : ℂ),
    ← Finset.smul_sum, neg_smul]

theorem right_action_normalized (S : SpinIndex → SpinIndex → ℂ) (m : ℕ) (hm : m ≠ 0)
    (P : BiPoly) :
    rightPolynomialAction (raised S) P =
      -(m : ℂ) • (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (linear (fun i j => C (S i j) : Matrix SpinIndex SpinIndex Poly) c *
          rightNormalized m [d] P)) := by
  rw [right_action_raised]
  simp_rw [rightPartial_normalized m hm]
  simp only [mul_smul_comm, smul_comm (epsilonUpper _ _) (m : ℂ),
    ← Finset.smul_sum, neg_smul]

end ProjectiveTwistorEinsteinGerms.QuadraticAlternatingAction
end
