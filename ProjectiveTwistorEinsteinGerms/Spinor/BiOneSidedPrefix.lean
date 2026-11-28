module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiPrefixAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiOneSidedPrefix

open FixedTangent Spinor MvPolynomial TensorSlotDiagonal BiTensorDiagonal
open AveragedTensorDiagonal BiPrefixAssembly
open scoped BigOperators

def leftPrefix (n m : ℕ) (F : SpinIndex → TensorArray n m) : TensorArray (n + 1) m :=
  fun s t => F (s 0) (Fin.tail s) t

def rightPrefix (n m : ℕ) (F : SpinIndex → TensorArray n m) : TensorArray n (m + 1) :=
  fun s t => F (t 0) s (Fin.tail t)

theorem arrayDiagonal_leftPrefix (n m : ℕ) (F : SpinIndex → TensorArray n m) :
    arrayDiagonal (n + 1) m (leftPrefix n m F) =
      ∑ c : SpinIndex, C (X c) * arrayDiagonal n m (F c) := by
  rw [arrayDiagonal_as_rows]
  simp only [leftPrefix, diagonal, Fin.cons_zero, Fin.tail_cons,
    diagonalOver_sum, diagonalOver_mul, arrayDiagonal_as_rows]

theorem arrayDiagonal_rightPrefix (n m : ℕ) (F : SpinIndex → TensorArray n m) :
    arrayDiagonal n (m + 1) (rightPrefix n m F) =
      ∑ c : SpinIndex, X c * arrayDiagonal n m (F c) := by
  rw [arrayDiagonal_as_rows, diagonalOver_succ]
  simp only [rightPrefix, Fin.cons_zero, Fin.tail_cons, arrayDiagonal_as_rows]

end ProjectiveTwistorEinsteinGerms.BiOneSidedPrefix
end
