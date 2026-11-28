module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiTensorDifferentiation

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery BiTensorDiagonal
open scoped BigOperators

def wordLinear (w : List SpinIndex) : Poly →ₗ[ℂ] Poly where
  toFun := wordDerivative w
  map_add' := wordDerivative_add w
  map_smul' := wordDerivative_smul w

def normalizedLinear (n : ℕ) (w : List SpinIndex) : Poly →ₗ[ℂ] Poly :=
  (((n.descFactorial w.length : ℕ) : ℂ))⁻¹ • wordLinear w

theorem normalizedLinear_apply (n : ℕ) (w : List SpinIndex) (P : Poly) :
    normalizedLinear n w P = normalized n w P := rfl

/-- A linear operation on the UNPRIMED coefficient polynomials, retaining
every independent PRIMED monomial and coefficient. -/
def liftCoefficients (f : Poly →ₗ[ℂ] Poly) : BiPoly →ₗ[ℂ] BiPoly :=
  let e : BiPoly ≃ₗ[ℂ] ((SpinIndex →₀ ℕ) →₀ Poly) := AddMonoidAlgebra.coeffLinearEquiv ℂ
  e.symm.toLinearMap.comp ((Finsupp.mapRange.linearMap f).comp e.toLinearMap)

theorem liftCoefficients_coeff (f : Poly →ₗ[ℂ] Poly) (P : BiPoly) (e : SpinIndex →₀ ℕ) :
    (liftCoefficients f P).coeff e = f (P.coeff e) := rfl

theorem liftCoefficients_monomial (f : Poly →ₗ[ℂ] Poly) (e : SpinIndex →₀ ℕ) (P : Poly) :
    liftCoefficients f (monomial e P) = monomial e (f P) := by
  apply MvPolynomial.ext
  intro k
  simp only [liftCoefficients_coeff, coeff_monomial]
  split_ifs <;> simp_all

def leftNormalized (n : ℕ) (w : List SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  liftCoefficients (normalizedLinear n w)

theorem leftNormalized_coeff (n : ℕ) (w : List SpinIndex) (P : BiPoly) (e : SpinIndex →₀ ℕ) :
    (leftNormalized n w P).coeff e = normalized n w (P.coeff e) := rfl

theorem leftNormalized_monomial (n : ℕ) (w : List SpinIndex) (e : SpinIndex →₀ ℕ) (P : Poly) :
    leftNormalized n w (monomial e P) = monomial e (normalized n w P) :=
  liftCoefficients_monomial (normalizedLinear n w) e P

/-- Literal partial derivatives in the PRIMED variables of the same
joint polynomial. Unprimed coefficient polynomials remain coefficients. -/
def rightWordDerivative : List SpinIndex → BiPoly → BiPoly
  | [], P => P
  | a :: w, P => rightWordDerivative w (pderiv a P)

def rightNormalized (m : ℕ) (w : List SpinIndex) (P : BiPoly) : BiPoly :=
  (((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • rightWordDerivative w P

theorem coefficientSlice_pderiv (d : SpinIndex →₀ ℕ) (a : SpinIndex) (P : BiPoly) :
    coefficientSlice d (pderiv a P) = pderiv a (coefficientSlice d P) := by
  apply MvPolynomial.ext
  intro e
  simp only [coefficientSlice_coeff, coeff_pderiv]
  have h := (MvPolynomial.lcoeff ℂ d).map_smul ((e a : ℂ) + 1) (P.coeff (e + Finsupp.single a 1))
  simpa only [MvPolynomial.lcoeff_apply, ← C_mul', map_add, map_natCast, map_one,
    smul_eq_mul, mul_comm] using h

theorem coefficientSlice_rightWord (d : SpinIndex →₀ ℕ) (w : List SpinIndex) (P : BiPoly) :
    coefficientSlice d (rightWordDerivative w P) = wordDerivative w (coefficientSlice d P) := by
  induction w generalizing P with
  | nil => rfl
  | cons a w ih =>
    change coefficientSlice d (rightWordDerivative w (pderiv a P)) =
      wordDerivative w (pderiv a (coefficientSlice d P))
    rw [ih, coefficientSlice_pderiv]

theorem coefficientSlice_rightNormalized (d : SpinIndex →₀ ℕ) (m : ℕ)
    (w : List SpinIndex) (P : BiPoly) :
    coefficientSlice d (rightNormalized m w P) = normalized m w (coefficientSlice d P) := by
  unfold rightNormalized normalized
  rw [(coefficientSlice d).map_smul, coefficientSlice_rightWord]

theorem liftCoefficients_pderiv (f : Poly →ₗ[ℂ] Poly) (a : SpinIndex) (P : BiPoly) :
    liftCoefficients f (pderiv a P) = pderiv a (liftCoefficients f P) := by
  apply MvPolynomial.ext
  intro e
  simp only [liftCoefficients_coeff, coeff_pderiv]
  have h := f.map_smul ((e a : ℂ) + 1) (P.coeff (e + Finsupp.single a 1))
  simpa only [← C_mul', map_add, map_natCast, map_one, mul_comm] using h

theorem liftCoefficients_rightWord (f : Poly →ₗ[ℂ] Poly) (w : List SpinIndex) (P : BiPoly) :
    liftCoefficients f (rightWordDerivative w P) = rightWordDerivative w (liftCoefficients f P) := by
  induction w generalizing P with
  | nil => rfl
  | cons a w ih =>
    change liftCoefficients f (rightWordDerivative w (pderiv a P)) =
      rightWordDerivative w (pderiv a (liftCoefficients f P))
    rw [ih, liftCoefficients_pderiv]

/-- The two independent source spin factors commute with their exact
falling-factorial normalizations, on every joint polynomial. -/
theorem normalized_commute (n m : ℕ) (w z : List SpinIndex) (P : BiPoly) :
    leftNormalized n w (rightNormalized m z P) = rightNormalized m z (leftNormalized n w P) := by
  unfold leftNormalized rightNormalized
  rw [map_smul, liftCoefficients_rightWord]

theorem coefficientSlice_ext {P Q : BiPoly} (h : ∀ d, coefficientSlice d P = coefficientSlice d Q) : P = Q := by
  apply MvPolynomial.ext
  intro e
  apply MvPolynomial.ext
  intro d
  simpa only [coefficientSlice_coeff] using congrArg (fun R : Poly => R.coeff e) (h d)

end ProjectiveTwistorEinsteinGerms.BiTensorDifferentiation
end
