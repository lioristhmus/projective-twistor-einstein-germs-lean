module

public import ProjectiveTwistorEinsteinGerms.Spinor.AveragedTensorDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SymmetricTensorProduct

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal AveragedTensorDiagonal
open scoped BigOperators

def splitAssignments (n k : ℕ) : (Fin (n + k) → SpinIndex) ≃
    (Fin n → SpinIndex) × (Fin k → SpinIndex) where
  toFun s := ((fun i => s (Fin.castAdd k i)), fun j => s (Fin.natAdd n j))
  invFun z := Fin.append z.1 z.2
  left_inv s := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · exact Fin.append_left _ _ l
    · exact Fin.append_right _ _ r
  right_inv z := by
    apply Prod.ext
    · funext i; exact Fin.append_left z.1 z.2 i
    · funext i; exact Fin.append_right z.1 z.2 i

theorem sum_assignments_append {R : Type*} [AddCommMonoid R] (n k : ℕ)
    (P : (Fin (n + k) → SpinIndex) → R) :
    (∑ u, P u) = ∑ s : Fin n → SpinIndex, ∑ r : Fin k → SpinIndex, P (Fin.append s r) := by
  calc
    _ = ∑ z : (Fin n → SpinIndex) × (Fin k → SpinIndex), P ((splitAssignments n k).symm z) :=
      (Fintype.sum_bijective (splitAssignments n k).symm (splitAssignments n k).symm.bijective
        _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

theorem slotExponent_append (n k : ℕ) (s : Fin n → SpinIndex) (r : Fin k → SpinIndex) :
    slotExponent (n + k) (Fin.append s r) = slotExponent n s + slotExponent k r := by
  simp [slotExponent, Fin.sum_univ_add]

/-- Multiplication of coefficient-ring diagonals is literal concatenation
of the ordered tensor inputs, before output symmetrization. -/
theorem diagonalOver_concat {R : Type*} [CommSemiring R] (n k : ℕ)
    (T : (Fin n → SpinIndex) → R) (S : (Fin k → SpinIndex) → R) :
    diagonalOver (n + k) (fun u => T (fun i => u (Fin.castAdd k i)) *
      S (fun j => u (Fin.natAdd n j))) = diagonalOver n T * diagonalOver k S := by
  unfold diagonalOver
  rw [sum_assignments_append n k, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [slotExponent_append, Fin.append_left, Fin.append_right, monomial_mul_monomial]

theorem diagonal_concat (n k : ℕ) (T : Components n) (S : Components k) :
    diagonal (n + k) (fun u => T (fun i => u (Fin.castAdd k i)) *
      S (fun j => u (Fin.natAdd n j))) = diagonal n T * diagonal k S := by
  simpa only [diagonalOver_complex] using diagonalOver_concat n k T S

def rawConcat (n m k l : ℕ) (A : TensorArray n m) (B : TensorArray k l) : TensorArray (n + k) (m + l) :=
  fun s t => A (fun i => s (Fin.castAdd k i)) (fun j => t (Fin.castAdd l j)) *
    B (fun i => s (Fin.natAdd n i)) (fun j => t (Fin.natAdd m j))

theorem rawConcat_apply (n m k l : ℕ) (A : TensorArray n m) (B : TensorArray k l)
    (s : Fin n → SpinIndex) (r : Fin k → SpinIndex) (t : Fin m → SpinIndex) (q : Fin l → SpinIndex) :
    rawConcat n m k l A B (Fin.append s r) (Fin.append t q) = A s t * B r q := by
  simp [rawConcat]

theorem arrayDiagonal_concat (n m k l : ℕ) (A : TensorArray n m) (B : TensorArray k l) :
    arrayDiagonal (n + k) (m + l) (rawConcat n m k l A B) =
      arrayDiagonal n m A * arrayDiagonal k l B := by
  calc
    _ = diagonalOver (m + l) (fun t => diagonal (n + k) (fun s => rawConcat n m k l A B s t)) :=
      arrayDiagonal_as_rows _ _ _
    _ = diagonalOver (m + l) (fun t =>
        diagonal n (fun s => A s (fun j => t (Fin.castAdd l j))) *
          diagonal k (fun r => B r (fun j => t (Fin.natAdd m j)))) := by
      apply congrArg (diagonalOver (m + l))
      funext t
      simpa only [rawConcat] using diagonal_concat n k
        (fun s => A s (fun j => t (Fin.castAdd l j)))
        (fun r => B r (fun j => t (Fin.natAdd m j)))
    _ = diagonalOver m (fun t => diagonal n (fun s => A s t)) *
        diagonalOver l (fun q => diagonal k (fun r => B r q)) :=
      diagonalOver_concat m l (fun t => diagonal n (fun s => A s t))
        (fun q => diagonal k (fun r => B r q))
    _ = _ := by rw [← arrayDiagonal_as_rows, ← arrayDiagonal_as_rows]

/-- The actual source symmetric tensor product: concatenate the original
ordered inputs and apply the existing factorial-normalized two-spin average. -/
def symmetricProduct (n m k l : ℕ) (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    MixedInput ℂ (n + k) (m + l) :=
  averagedTensor (n + k) (m + l) (rawConcat n m k l (tensorArray n m U) (tensorArray k l V))

theorem product_components (n m k l : ℕ) (U : MixedInput ℂ n m) (V : MixedInput ℂ k l)
    (s : Fin (n + k) → SpinIndex) (t : Fin (m + l) → SpinIndex) :
    tensorArray (n + k) (m + l) (symmetricProduct n m k l U V) s t =
      NestedFreeProjection.average (rawConcat n m k l (tensorArray n m U) (tensorArray k l V)) s t :=
  averagedTensor_components _ _ _ s t

theorem joint_symmetricProduct (n m k l : ℕ) (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    jointDiagonal (n + k) (m + l) (symmetricProduct n m k l U V) =
      jointDiagonal n m U * jointDiagonal k l V := by
  rw [symmetricProduct, joint_averagedTensor, arrayDiagonal_concat,
    arrayDiagonal_actual, arrayDiagonal_actual]

end ProjectiveTwistorEinsteinGerms.SymmetricTensorProduct
end
