module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiTensorSeparation

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open scoped BigOperators

def leftLift : Poly →ₐ[ℂ] BiPoly := IsScalarTower.toAlgHom ℂ Poly BiPoly

def primedLift : Poly →ₐ[ℂ] BiPoly := MvPolynomial.mapAlgHom (Algebra.ofId ℂ Poly)

theorem leftLift_apply (f : Poly) : leftLift f = C f := rfl

theorem primedLift_apply (g : Poly) : primedLift g = MvPolynomial.map C g := rfl

theorem primedLift_coeff (g : Poly) (d : SpinIndex →₀ ℕ) :
    (primedLift g).coeff d = C (g.coeff d) := by
  rw [primedLift_apply, coeff_map]

/-- Independent unprimed and primed polynomial factors inside the SAME
faithful joint polynomial ring. General inputs are finite sums of these. -/
def separate (f g : Poly) : BiPoly := leftLift f * primedLift g

theorem separate_coeff (f g : Poly) (d : SpinIndex →₀ ℕ) :
    (separate f g).coeff d = f * C (g.coeff d) := by
  rw [separate, leftLift_apply, coeff_C_mul, primedLift_coeff]

theorem separate_sum_left {ι : Type*} [Fintype ι] (f : ι → Poly) (g : Poly) :
    separate (∑ i, f i) g = ∑ i, separate (f i) g := by
  simp only [separate, map_sum, Finset.sum_mul]

theorem separate_sum_right {ι : Type*} [Fintype ι] (f : Poly) (g : ι → Poly) :
    separate f (∑ i, g i) = ∑ i, separate f (g i) := by
  simp only [separate, map_sum, Finset.mul_sum]

theorem separate_prod {ι : Type*} [Fintype ι] (f g : ι → Poly) :
    separate (∏ i, f i) (∏ i, g i) = ∏ i, separate (f i) (g i) := by
  simp only [separate, map_prod, Finset.prod_mul_distrib]

theorem separate_smul (c d : ℂ) (f g : Poly) :
    separate (c • f) (d • g) = (c * d) • separate f g := by
  simp only [separate, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm d c]

theorem leftNormalized_separate (n : ℕ) (w : List SpinIndex) (f g : Poly) :
    leftNormalized n w (separate f g) = separate (normalized n w f) g := by
  apply MvPolynomial.ext
  intro d
  rw [leftNormalized_coeff, separate_coeff, separate_coeff]
  have hs : f * C (g.coeff d) = (g.coeff d) • f := by rw [mul_comm, C_mul']
  rw [hs]
  calc
    _ = (g.coeff d) • normalized n w f := by
      simpa only [normalizedLinear_apply] using (normalizedLinear n w).map_smul (g.coeff d) f
    _ = _ := by rw [mul_comm, C_mul']

theorem pderiv_separate (a : SpinIndex) (f g : Poly) :
    pderiv a (separate f g) = separate f (pderiv a g) := by
  simp only [separate, leftLift_apply, primedLift_apply, pderiv_mul,
    pderiv_C, zero_mul, zero_add, pderiv_map]

theorem rightWord_separate (w : List SpinIndex) (f g : Poly) :
    rightWordDerivative w (separate f g) = separate f (wordDerivative w g) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    change rightWordDerivative w (pderiv a (separate f g)) = separate f (wordDerivative w (pderiv a g))
    rw [pderiv_separate, ih]

theorem rightNormalized_separate (m : ℕ) (w : List SpinIndex) (f g : Poly) :
    rightNormalized m w (separate f g) = separate f (normalized m w g) := by
  unfold rightNormalized normalized
  rw [rightWord_separate]
  change (((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • (leftLift f * primedLift (wordDerivative w g)) =
    leftLift f * primedLift ((((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • wordDerivative w g)
  have h : primedLift ((((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • wordDerivative w g) =
      (((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • primedLift (wordDerivative w g) :=
    primedLift.toLinearMap.map_smul _ _
  rw [h]
  exact (mul_smul_comm _ _ _).symm

def rightWordLinear : List SpinIndex → BiPoly →ₗ[ℂ] BiPoly
  | [] => LinearMap.id
  | a :: w => (rightWordLinear w).comp ((pderiv (R := Poly) a).toLinearMap.restrictScalars ℂ)

theorem rightWordLinear_apply (w : List SpinIndex) (P : BiPoly) :
    rightWordLinear w P = rightWordDerivative w P := by
  induction w generalizing P with
  | nil => rfl
  | cons a w ih => exact ih (pderiv a P)

def rightNormalizedLinear (m : ℕ) (w : List SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  (((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • rightWordLinear w

theorem rightNormalizedLinear_apply (m : ℕ) (w : List SpinIndex) (P : BiPoly) :
    rightNormalizedLinear m w P = rightNormalized m w P := by
  change (((m.descFactorial w.length : ℕ) : ℂ))⁻¹ • rightWordLinear w P = _
  rw [rightWordLinear_apply]
  rfl

theorem bothNormalized_separate (n m : ℕ) (w z : List SpinIndex) (f g : Poly) :
    leftNormalized n w (rightNormalized m z (separate f g)) =
      separate (normalized n w f) (normalized m z g) := by
  rw [rightNormalized_separate, leftNormalized_separate]

theorem monomial_separate (d : SpinIndex →₀ ℕ) (f : Poly) :
    (monomial d f : BiPoly) = separate f (monomial d 1) := by
  apply MvPolynomial.ext
  intro e
  rw [separate_coeff, coeff_monomial, coeff_monomial]
  split_ifs <;> simp_all

/-- Every original mixed tensor, with ALL original ordered primed slots
and multiplicities. This is an equality on arbitrary tensors, not a pure
tensor restriction or a new component normalization. -/
theorem joint_separate_expansion (n m : ℕ) (U : MixedInput ℂ n m) :
    jointDiagonal n m U = ∑ t : Fin m → SpinIndex,
      separate (diagonal n (leftComponents n m U t)) (monomial (slotExponent m t) 1) := by
  unfold jointDiagonal diagonalOver
  apply Finset.sum_congr rfl
  intro t _
  exact monomial_separate _ _

end ProjectiveTwistorEinsteinGerms.BiTensorSeparation
end
