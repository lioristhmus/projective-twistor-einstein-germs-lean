module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDiagonal
public import ProjectiveTwistorEinsteinGerms.Spinor.NestedFreeProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AveragedTensorDiagonal

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal Equiv
open scoped BigOperators

abbrev TensorArray (n m : ℕ) := NestedFreeProjection.BiArray (Fin n) (Fin m)

theorem slotExponent_precompose (n : ℕ) (s : Fin n → SpinIndex) (π : Perm (Fin n)) :
    slotExponent n (s ∘ π) = slotExponent n s := by
  unfold slotExponent
  exact Equiv.sum_comp π (fun i => Finsupp.single (s i) 1)

theorem diagonalOver_precompose {R : Type*} [CommSemiring R] (n : ℕ)
    (T : (Fin n → SpinIndex) → R) (π : Perm (Fin n)) :
    diagonalOver n (fun s => T (s ∘ π)) = diagonalOver n T := by
  let e : (Fin n → SpinIndex) ≃ (Fin n → SpinIndex) :=
    { toFun := fun s => s ∘ π
      invFun := fun s => s ∘ π.symm
      left_inv := by intro s; funext i; simp
      right_inv := by intro s; funext i; simp }
  unfold diagonalOver
  calc
    _ = ∑ s : Fin n → SpinIndex, monomial (slotExponent n (s ∘ π)) (T (s ∘ π)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [slotExponent_precompose]
    _ = _ := Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)

theorem diagonal_precompose (n : ℕ) (T : Components n) (π : Perm (Fin n)) :
    diagonal n (fun s => T (s ∘ π)) = diagonal n T := by
  rw [← diagonalOver_complex, ← diagonalOver_complex]
  exact diagonalOver_precompose n T π

/-- Full ordered two-spin polynomial BEFORE any output symmetrization. -/
def arrayDiagonal (n m : ℕ) (A : TensorArray n m) : BiPoly :=
  ∑ t : Fin m → SpinIndex, ∑ s : Fin n → SpinIndex,
    monomial (slotExponent m t) (monomial (slotExponent n s) (A s t))

theorem arrayDiagonal_as_rows (n m : ℕ) (A : TensorArray n m) :
    arrayDiagonal n m A = diagonalOver m (fun t => diagonal n (fun s => A s t)) := by
  unfold arrayDiagonal diagonalOver
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  rw [← diagonalOver_complex n (fun s => A s t)]
  unfold diagonalOver
  rw [map_sum]

def entryLinear (n m : ℕ) (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) : TensorArray n m →ₗ[ℂ] ℂ where
  toFun A := A s t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrayDiagonalLinear (n m : ℕ) : TensorArray n m →ₗ[ℂ] BiPoly :=
  ∑ t : Fin m → SpinIndex, ∑ s : Fin n → SpinIndex,
    ((monomial (slotExponent m t) : Poly →ₗ[Poly] BiPoly).restrictScalars ℂ).comp
      ((monomial (slotExponent n s) : ℂ →ₗ[ℂ] Poly).comp (entryLinear n m s t))

theorem arrayDiagonalLinear_apply (n m : ℕ) (A : TensorArray n m) :
    arrayDiagonalLinear n m A = arrayDiagonal n m A := by
  simp [arrayDiagonalLinear, arrayDiagonal, entryLinear]

theorem arrayDiagonal_reindex (n m : ℕ) (A : TensorArray n m) (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    arrayDiagonal n m (NestedFreeProjection.reindex π τ A) = arrayDiagonal n m A := by
  simp only [arrayDiagonal_as_rows]
  change diagonalOver m (fun t => diagonal n (fun s => A (s ∘ π) (t ∘ τ))) = _
  calc
    _ = diagonalOver m (fun t => diagonal n (fun s => A s (t ∘ τ))) :=
      congrArg (diagonalOver m) (funext (fun t => diagonal_precompose n (fun s => A s (t ∘ τ)) π))
    _ = _ := diagonalOver_precompose m (fun t => diagonal n (fun s => A s t)) τ

theorem average_as_sum (n m : ℕ) (A : TensorArray n m) :
    NestedFreeProjection.average A =
      ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ))⁻¹ •
        ∑ π : Perm (Fin n), ∑ τ : Perm (Fin m), NestedFreeProjection.reindex π τ A := by
  funext s t
  simp only [NestedFreeProjection.average, NestedFreeProjection.reindex,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro π _
  apply Finset.sum_congr (by ext; simp)
  intro τ _
  rfl

theorem arrayDiagonal_average (n m : ℕ) (A : TensorArray n m) :
    arrayDiagonal n m (NestedFreeProjection.average A) = arrayDiagonal n m A := by
  rw [← arrayDiagonalLinear_apply n m (NestedFreeProjection.average A), average_as_sum]
  rw [map_smul, map_sum]
  simp only [map_sum, arrayDiagonalLinear_apply, arrayDiagonal_reindex]
  have hs : (∑ _π : Perm (Fin n), ∑ _τ : Perm (Fin m), arrayDiagonal n m A) =
      ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ)) • arrayDiagonal n m A := by
    calc
      _ = ∑ _π : Perm (Fin n), ∑ _τ : Perm (Fin m), (1 : ℂ) • arrayDiagonal n m A := by simp
      _ = (∑ _π : Perm (Fin n), ∑ _τ : Perm (Fin m), (1 : ℂ)) • arrayDiagonal n m A := by
        simp only [Finset.sum_smul]
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hs, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem average_invariant (n m : ℕ) (A : TensorArray n m)
    (π : Perm (Fin n)) (τ : Perm (Fin m)) (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    NestedFreeProjection.average A (s ∘ π) (t ∘ τ) = NestedFreeProjection.average A s t := by
  have h := NestedFreeProjection.average_transport π.symm τ.symm A
  change NestedFreeProjection.average (NestedFreeProjection.reindex π τ A) =
    NestedFreeProjection.reindex π τ (NestedFreeProjection.average A) at h
  rw [NestedFreeProjection.average_reindex] at h
  exact (congrArg (fun B : TensorArray n m => B s t) h).symm

theorem average_count_eq (n m : ℕ) (A : TensorArray n m)
    (s r : Fin n → SpinIndex) (t q : Fin m → SpinIndex)
    (hs : onesCount s = onesCount r) (ht : onesCount t = onesCount q) :
    NestedFreeProjection.average A s t = NestedFreeProjection.average A r q := by
  obtain ⟨π, hπ⟩ := exists_perm_of_onesCount_eq s r hs
  obtain ⟨τ, hτ⟩ := exists_perm_of_onesCount_eq t q ht
  have h := average_invariant n m A π τ s t
  rw [hπ, hτ] at h
  exact h.symm

theorem average_factorial (n m : ℕ) (A : TensorArray n m) (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    NestedFreeProjection.average A s t =
      ((n.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
        ∑ π : Perm (Fin n), ∑ τ : Perm (Fin m), A (s ∘ π) (t ∘ τ) := by
  simp only [NestedFreeProjection.average, Fintype.card_perm, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro π _
  apply Finset.sum_congr (by ext; simp)
  intro τ _
  rfl

def tensorArray (n m : ℕ) (U : MixedInput ℂ n m) : TensorArray n m :=
  fun s t => mixedComponent ℂ n m (onesCount s) (onesCount t) U

theorem arrayDiagonal_actual (n m : ℕ) (U : MixedInput ℂ n m) :
    arrayDiagonal n m (tensorArray n m U) = jointDiagonal n m U :=
  arrayDiagonal_as_rows n m (tensorArray n m U)

/-- Restore the original actual mixed tensor after averaging BOTH source
spin types with the already accepted factorial-normalized projection. -/
def averagedTensor (n m : ℕ) (A : TensorArray n m) : MixedInput ℂ n m :=
  (mixedRecordLinearEquiv ℂ n m).symm
    (fun k => NestedFreeProjection.average A (canonicalSlots k.1) (canonicalSlots k.2))

theorem averagedTensor_components (n m : ℕ) (A : TensorArray n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    tensorArray n m (averagedTensor n m A) s t = NestedFreeProjection.average A s t := by
  change mixedComponent ℂ n m (onesCount s) (onesCount t) (averagedTensor n m A) = _
  rw [averagedTensor, mixedComponent_inverse]
  exact average_count_eq n m A (canonicalSlots (onesCount s)) s (canonicalSlots (onesCount t)) t
    (onesCount_canonicalSlots _) (onesCount_canonicalSlots _)

theorem joint_averagedTensor (n m : ℕ) (A : TensorArray n m) :
    jointDiagonal n m (averagedTensor n m A) = arrayDiagonal n m A := by
  calc
    _ = arrayDiagonal n m (tensorArray n m (averagedTensor n m A)) := (arrayDiagonal_actual n m _).symm
    _ = arrayDiagonal n m (NestedFreeProjection.average A) :=
      congrArg (arrayDiagonal n m) (funext (fun s => funext (fun t => averagedTensor_components n m A s t)))
    _ = _ := arrayDiagonal_average n m A

end ProjectiveTwistorEinsteinGerms.AveragedTensorDiagonal
end
