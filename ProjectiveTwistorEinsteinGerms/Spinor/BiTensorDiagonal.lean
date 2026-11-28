module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorDiagonalRecovery
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiTensorDiagonal

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery
open scoped BigOperators

/-- Outer variables are primed; their coefficient polynomials use the
independent unprimed spin variables. No spin types are identified. -/
abbrev BiPoly := MvPolynomial SpinIndex Poly

def slotExponent (n : ℕ) (s : Fin n → SpinIndex) : SpinIndex →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (s i) 1

theorem prod_X_eq_monomial (R : Type*) [CommSemiring R] (n : ℕ) (s : Fin n → SpinIndex) :
    (∏ i : Fin n, (X (s i) : MvPolynomial SpinIndex R)) = monomial (slotExponent n s) 1 := by
  induction n with
  | zero => simp [slotExponent]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih]
    have he : slotExponent (n + 1) s = Finsupp.single (s 0) 1 + slotExponent n (fun i => s i.succ) := by
      simp [slotExponent, Fin.sum_univ_succ]
    rw [he]
    simp only [X, monomial_mul_monomial, one_mul]

def diagonalOver {R : Type*} [CommSemiring R] (n : ℕ) (T : (Fin n → SpinIndex) → R) :
    MvPolynomial SpinIndex R :=
  ∑ s : Fin n → SpinIndex, monomial (slotExponent n s) (T s)

theorem diagonalOver_complex (n : ℕ) (T : Components n) : diagonalOver n T = diagonal n T := by
  unfold diagonalOver
  rw [diagonal_expansion]
  apply Finset.sum_congr rfl
  intro s _
  rw [prod_X_eq_monomial ℂ n s, C_mul_monomial, mul_one]

/-- Apply an unprimed coefficient functional to every primed coefficient. -/
def coefficientSlice (d : SpinIndex →₀ ℕ) : BiPoly →ₗ[ℂ] Poly :=
  let src : BiPoly ≃ₗ[ℂ] ((SpinIndex →₀ ℕ) →₀ Poly) := AddMonoidAlgebra.coeffLinearEquiv ℂ
  let dst : Poly ≃ₗ[ℂ] ((SpinIndex →₀ ℕ) →₀ ℂ) := AddMonoidAlgebra.coeffLinearEquiv ℂ
  dst.symm.toLinearMap.comp ((Finsupp.mapRange.linearMap (MvPolynomial.lcoeff ℂ d)).comp src.toLinearMap)

theorem coefficientSlice_coeff (d e : SpinIndex →₀ ℕ) (P : BiPoly) :
    (coefficientSlice d P).coeff e = (P.coeff e).coeff d := rfl

theorem coefficientSlice_monomial (d e : SpinIndex →₀ ℕ) (P : Poly) :
    coefficientSlice d (monomial e P) = monomial e (P.coeff d) := by
  apply MvPolynomial.ext
  intro k
  simp only [coefficientSlice_coeff, coeff_monomial]
  split_ifs <;> simp_all

theorem coefficientSlice_diagonalOver (d : SpinIndex →₀ ℕ) (m : ℕ)
    (T : (Fin m → SpinIndex) → Poly) :
    coefficientSlice d (diagonalOver m T) = diagonal m (fun t => (T t).coeff d) := by
  rw [diagonalOver, map_sum]
  simp_rw [coefficientSlice_monomial]
  exact diagonalOver_complex m (fun t => (T t).coeff d)

def jointDiagonal (n m : ℕ) (U : MixedInput ℂ n m) : BiPoly :=
  diagonalOver m (fun t => diagonal n (leftComponents n m U t))

/-- Literal full two-spin diagonal: every ordered assignment of BOTH
spin factors appears with its original component and multiplicity. -/
theorem joint_expansion (n m : ℕ) (U : MixedInput ℂ n m) :
    jointDiagonal n m U = ∑ t : Fin m → SpinIndex, monomial (slotExponent m t)
      (∑ s : Fin n → SpinIndex, C (mixedComponent ℂ n m (onesCount s) (onesCount t) U) *
        ∏ i : Fin n, X (s i)) := by
  unfold jointDiagonal diagonalOver
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (monomial (slotExponent m t)) (diagonal_expansion n (leftComponents n m U t))

theorem row_coeff_countSymmetric (n m : ℕ) (U : MixedInput ℂ n m) (d : SpinIndex →₀ ℕ) :
    CountSymmetric m (fun t => (diagonal n (leftComponents n m U t)).coeff d) := by
  intro t r h
  apply congrArg (fun T : Components n => (diagonal n T).coeff d)
  funext s
  simp only [leftComponents, h]

theorem coefficientSlice_joint (n m : ℕ) (U : MixedInput ℂ n m) (d : SpinIndex →₀ ℕ) :
    coefficientSlice d (jointDiagonal n m U) =
      diagonal m (fun t => (diagonal n (leftComponents n m U t)).coeff d) :=
  coefficientSlice_diagonalOver d m _

/-- Equality of ONE joint two-spin polynomial implies equality of the
ORIGINAL arbitrary mixed tensor. No pure-tensor restriction is imposed. -/
theorem joint_diagonal_injective (n m : ℕ) : Function.Injective (jointDiagonal n m) := by
  intro U V h
  apply mixed_left_diagonal_ext n m U V
  intro t
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (coefficientSlice d) h
  simp only [coefficientSlice_joint] at hd
  have hc := diagonal_ext m _ _ (row_coeff_countSymmetric n m U d) (row_coeff_countSymmetric n m V d) hd
  exact congrFun hc t

end ProjectiveTwistorEinsteinGerms.BiTensorDiagonal
end
