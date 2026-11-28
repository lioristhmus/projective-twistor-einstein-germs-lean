module

public import ProjectiveTwistorEinsteinGerms.Spinor.AveragedTensorDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiPrefixAssembly

open FixedTangent Spinor MvPolynomial TensorSlotDiagonal BiTensorDiagonal
open AveragedTensorDiagonal
open scoped BigOperators

theorem sum_prefix {R : Type*} [AddCommMonoid R] (n : ℕ)
    (P : (Fin (n + 1) → SpinIndex) → R) :
    (∑ s, P s) = ∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, P (Fin.cons a s) := by
  calc
    _ = ∑ z : SpinIndex × (Fin n → SpinIndex), P ((splitFirst n).symm z) :=
      (Fintype.sum_bijective (splitFirst n).symm (splitFirst n).symm.bijective
        _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

theorem slotExponent_cons (n : ℕ) (a : SpinIndex) (s : Fin n → SpinIndex) :
    slotExponent (n + 1) (Fin.cons a s) = Finsupp.single a 1 + slotExponent n s := by
  simp [slotExponent, Fin.sum_univ_succ]

theorem diagonalOver_succ {R : Type*} [CommSemiring R] (m : ℕ)
    (F : (Fin (m + 1) → SpinIndex) → R) :
    diagonalOver (m + 1) F =
      ∑ b : SpinIndex, X b * diagonalOver m (fun t => F (Fin.cons b t)) := by
  unfold diagonalOver
  rw [sum_prefix m]
  simp only [slotExponent_cons, Finset.mul_sum, X, monomial_mul_monomial, one_mul]

theorem diagonalOver_sum {R ι : Type*} [CommSemiring R] [Fintype ι] (m : ℕ)
    (F : ι → (Fin m → SpinIndex) → R) :
    diagonalOver m (fun t => ∑ i, F i t) = ∑ i, diagonalOver m (F i) := by
  unfold diagonalOver
  simp only [map_sum]
  exact Finset.sum_comm

theorem diagonalOver_mul {R : Type*} [CommSemiring R] (m : ℕ) (z : R)
    (F : (Fin m → SpinIndex) → R) :
    diagonalOver m (fun t => z * F t) = C z * diagonalOver m F := by
  simp only [diagonalOver, Finset.mul_sum, C_mul_monomial]

/-- The two free indices are assembled as the first slots of their
original independent spin factors. No symmetric-factorial mean occurs here. -/
def prefixArray (n m : ℕ) (F : SpinIndex → SpinIndex → TensorArray n m) :
    TensorArray (n + 1) (m + 1) :=
  fun s t => F (s 0) (t 0) (Fin.tail s) (Fin.tail t)

/-- Multiplication by the two free spin variables has coefficient ONE.
All original ordered component multiplicities are retained. -/
theorem arrayDiagonal_prefix (n m : ℕ) (F : SpinIndex → SpinIndex → TensorArray n m) :
    arrayDiagonal (n + 1) (m + 1) (prefixArray n m F) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * arrayDiagonal n m (F c d) := by
  rw [arrayDiagonal_as_rows, diagonalOver_succ]
  calc
    _ = ∑ d : SpinIndex, X d * diagonalOver m (fun t =>
        ∑ c : SpinIndex, X c * diagonal n (fun s => F c d s t)) := by
      simp only [prefixArray, Fin.cons_zero, Fin.tail_cons, diagonal]
    _ = ∑ d : SpinIndex, ∑ c : SpinIndex,
        X d * (C (X c) * arrayDiagonal n m (F c d)) := by
      simp only [diagonalOver_sum, diagonalOver_mul, Finset.mul_sum, arrayDiagonal_as_rows]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring

end ProjectiveTwistorEinsteinGerms.BiPrefixAssembly
end
