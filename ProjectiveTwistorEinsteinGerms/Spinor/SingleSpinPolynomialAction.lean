module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SingleSpinPolynomialAction

open FixedTangent Spinor MvPolynomial TensorSlotDiagonal BiTensorDiagonal
open scoped BigOperators

variable {R : Type*} [CommRing R]

abbrev Coordinates (R : Type*) (n : ℕ) := (Fin n → SpinIndex) → R

def diagonalLinear (n : ℕ) : Coordinates R n →ₗ[R] MvPolynomial SpinIndex R :=
  ∑ s : Fin n → SpinIndex,
    (monomial (slotExponent n s) : R →ₗ[R] MvPolynomial SpinIndex R).comp (LinearMap.proj s)

theorem diagonalLinear_apply (n : ℕ) (T : Coordinates R n) :
    diagonalLinear n T = diagonalOver n T := by
  simp [diagonalLinear, diagonalOver]

theorem diagonal_add (n : ℕ) (T S : Coordinates R n) :
    diagonalOver n (T + S) = diagonalOver n T + diagonalOver n S := by
  simpa only [diagonalLinear_apply] using (diagonalLinear n : Coordinates R n →ₗ[R] _).map_add T S

theorem diagonal_smul (n : ℕ) (c : R) (T : Coordinates R n) :
    diagonalOver n (c • T) = c • diagonalOver n T := by
  simpa only [diagonalLinear_apply] using (diagonalLinear n : Coordinates R n →ₗ[R] _).map_smul c T

theorem diagonal_sum {ι : Type*} [Fintype ι] (n : ℕ) (T : ι → Coordinates R n) :
    diagonalOver n (∑ i, T i) = ∑ i, diagonalOver n (T i) := by
  simpa only [diagonalLinear_apply] using map_sum (diagonalLinear n : Coordinates R n →ₗ[R] _) T Finset.univ

theorem sum_coordinates_cons {A : Type*} [AddCommMonoid A] (n : ℕ)
    (F : (Fin (n + 1) → SpinIndex) → A) :
    (∑ s, F s) = ∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, F (Fin.cons a s) := by
  calc
    _ = ∑ p : SpinIndex × (Fin n → SpinIndex), F ((splitFirst n).symm p) :=
      ((splitFirst n).symm.sum_comp F).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem slotExponent_cons (n : ℕ) (a : SpinIndex) (s : Fin n → SpinIndex) :
    slotExponent (n + 1) (Fin.cons a s) = Finsupp.single a 1 + slotExponent n s := by
  simp [slotExponent, Fin.sum_univ_succ]

theorem diagonal_succ (n : ℕ) (T : Coordinates R (n + 1)) :
    diagonalOver (n + 1) T =
      ∑ a : SpinIndex, X a * diagonalOver n (fun s => T (Fin.cons a s)) := by
  unfold diagonalOver
  rw [sum_coordinates_cons]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [slotExponent_cons]
  simp only [X, monomial_mul_monomial, one_mul]

/-- The literal positive action in every ordered slot, without dropping multiplicity. -/
def slotAction (A : Matrix SpinIndex SpinIndex R) (n : ℕ) (T : Coordinates R n) : Coordinates R n :=
  fun s => ∑ i : Fin n, ∑ b : SpinIndex, A b (s i) * T (Function.update s i b)

theorem update_cons_zero (n : ℕ) (a b : SpinIndex) (s : Fin n → SpinIndex) :
    Function.update (Fin.cons a s : Fin (n + 1) → SpinIndex) 0 b = Fin.cons b s := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

theorem update_cons_succ (n : ℕ) (a b : SpinIndex) (s : Fin n → SpinIndex) (i : Fin n) :
    Function.update (Fin.cons a s : Fin (n + 1) → SpinIndex) i.succ b =
      Fin.cons a (Function.update s i b) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have h : (0 : Fin (n + 1)) ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = i.val + 1 at hv
      omega
    rw [Function.update_of_ne h]
    rfl
  · by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem slotAction_cons (A : Matrix SpinIndex SpinIndex R) (n : ℕ)
    (T : Coordinates R (n + 1)) (a : SpinIndex) (s : Fin n → SpinIndex) :
    slotAction A (n + 1) T (Fin.cons a s) =
      (∑ b : SpinIndex, A b a * T (Fin.cons b s)) +
        slotAction A n (fun t => T (Fin.cons a t)) s := by
  unfold slotAction
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, update_cons_zero, update_cons_succ]

/-- The induced polynomial action uses the same column-input convention. -/
def polynomialAction (A : Matrix SpinIndex SpinIndex R) :
    Derivation R (MvPolynomial SpinIndex R) (MvPolynomial SpinIndex R) :=
  ∑ a : SpinIndex, ∑ b : SpinIndex, (C (A b a) * X a) • pderiv b

theorem polynomialAction_X (A : Matrix SpinIndex SpinIndex R) (a : SpinIndex) :
    polynomialAction A (X a) = ∑ b : SpinIndex, C (A a b) * X b := by
  fin_cases a <;> simp [polynomialAction, Derivation.smul_apply]

/-- Every ordered component and every slot contributes. This holds for arbitrary
arrays over any commutative ring, before imposing symmetric-input hypotheses. -/
theorem diagonal_slotAction (A : Matrix SpinIndex SpinIndex R) (n : ℕ) (T : Coordinates R n) :
    diagonalOver n (slotAction A n T) = polynomialAction A (diagonalOver n T) := by
  induction n with
  | zero => simp [slotAction, diagonalOver, slotExponent, polynomialAction]
  | succ n ih =>
      have hs (a : SpinIndex) :
          (fun s => slotAction A (n + 1) T (Fin.cons a s)) =
            (∑ b : SpinIndex, A b a • (fun s => T (Fin.cons b s))) +
              slotAction A n (fun s => T (Fin.cons a s)) := by
        funext s
        simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          slotAction_cons A n T a s
      rw [diagonal_succ, diagonal_succ, map_sum]
      simp_rw [hs, diagonal_add, diagonal_sum, diagonal_smul, ih,
        Derivation.leibniz, polynomialAction_X]
      simp only [← MvPolynomial.C_mul', smul_eq_mul, mul_add,
        Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

end ProjectiveTwistorEinsteinGerms.SingleSpinPolynomialAction
end
