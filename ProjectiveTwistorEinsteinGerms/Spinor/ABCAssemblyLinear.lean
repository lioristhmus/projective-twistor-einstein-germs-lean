module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCAssemblyLinear

open FixedTangent Spinor TensorUpperIsometry ActualABCAssembly ABCAtomicMass
open BiTensorDiagonal BiTensorDifferentiation TensorAverageAdjoint
open NormalizedFreeIndexPolynomial
open scoped BigOperators

private def upperL (n m : ℕ) (a : SpinIndex) :
    MixedInput ℂ (n + 1) m →ₗ[ℂ] MixedInput ℂ n m where
  toFun U := leftUpper n m U a
  map_add' U V := by
    apply joint_diagonal_injective n m
    simp only [joint_leftUpper, joint_add, map_add]
  map_smul' z U := by
    apply joint_diagonal_injective n m
    simp only [joint_leftUpper, joint_smul, map_smul, RingHom.id_apply]

private def upperR (n m : ℕ) (b : SpinIndex) :
    MixedInput ℂ n (m + 1) →ₗ[ℂ] MixedInput ℂ n m where
  toFun U := rightUpper n m U b
  map_add' U V := by
    apply joint_diagonal_injective n m
    simp only [joint_rightUpper, joint_add]
    apply coefficientSlice_ext
    intro d
    simp only [coefficientSlice_rightNormalized, map_add]
    exact (normalizedLinear (m + 1) [b]).map_add _ _
  map_smul' z U := by
    apply joint_diagonal_injective n m
    simp only [joint_rightUpper, joint_smul, RingHom.id_apply]
    apply coefficientSlice_ext
    intro d
    simp only [coefficientSlice_rightNormalized, map_smul]
    exact (normalizedLinear (m + 1) [b]).map_smul z _

private def lowerL (n m : ℕ) (a : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ (n + 1) m where
  toFun U := TensorLowerNorm.lower n m U a
  map_add' U V := by
    apply joint_diagonal_injective (n + 1) m
    simp only [TensorLowerNorm.joint_lower, joint_add]
    split_ifs <;> simp only [mul_add, neg_add]
  map_smul' z U := by
    apply joint_diagonal_injective (n + 1) m
    simp only [TensorLowerNorm.joint_lower, joint_smul]
    split_ifs <;> simp only [mul_smul_comm, smul_neg, RingHom.id_apply]

private def lowerR (n m : ℕ) (b : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n (m + 1) where
  toFun U := TensorRightLowerNorm.rightLower n m U b
  map_add' U V := by
    apply joint_diagonal_injective n (m + 1)
    simp only [TensorRightLowerNorm.joint_rightLower, joint_add]
    split_ifs <;> simp only [mul_add, neg_add]
  map_smul' z U := by
    apply joint_diagonal_injective n (m + 1)
    simp only [TensorRightLowerNorm.joint_rightLower, joint_smul]
    split_ifs <;> simp only [mul_smul_comm, smul_neg, RingHom.id_apply]

private def rawLinear (n m : ℕ) (ab : SpinIndex × SpinIndex) :
    (MixedInput ℂ n (m + 2) × MixedInput ℂ (n + 2) m × MixedInput ℂ n m) →ₗ[ℂ]
      MixedInput ℂ (n + 1) (m + 1) :=
  ((lowerL n (m + 1) ab.1).comp (upperR n (m + 1) ab.2)).comp (LinearMap.fst ℂ _ _) +
  ((lowerR (n + 1) m ab.2).comp (upperL (n + 1) m ab.1)).comp
    ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) +
  ((lowerL n (m + 1) ab.1).comp (lowerR n m ab.2)).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))

/-- The ORIGINAL coefficient evaluation and raw ABC restoration form
a complex-linear map. No independent operator or reconstruction field. -/
def assembleLinear {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    Blocks p q n m →ₗ[ℂ] ((SpinIndex × SpinIndex) → MixedInput ℂ (n + 1) (m + 1)) where
  toFun B := assemble B U
  map_add' B C := by
    funext ab
    change rawLinear n m ab
      ((B.1.val U, B.2.1.val U, B.2.2.val U) +
        (C.1.val U, C.2.1.val U, C.2.2.val U)) = _
    exact (rawLinear n m ab).map_add _ _
  map_smul' z B := by
    funext ab
    change rawLinear n m ab (z • (B.1.val U, B.2.1.val U, B.2.2.val U)) = _
    exact (rawLinear n m ab).map_smul z _

theorem assemble_sum {ι : Type*} {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (s : Finset ι) (B : ι → Blocks p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    assemble (∑ i ∈ s, B i) U = ∑ i ∈ s, assemble (B i) U :=
  map_sum (assembleLinear U) B s

theorem mass_sum_le {ι : Type*} {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (s : Finset ι) (B : ι → Blocks p q n m) :
    mass (∑ i ∈ s, B i) ≤ ∑ i ∈ s, mass (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mass_zero, le_refl]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (mass_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- Construct the same original finite sum of coefficient witnesses,
retaining full-input evaluation and the sum of their original masses. -/
theorem finite_source_sum {ι : Type*} {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (s : Finset ι) (B : ι → Blocks p q n m) :
    ∃ D : Blocks p q n m,
      (∀ U : ∀ i, MixedInput ℂ (p i) (q i),
        assemble D U = ∑ i ∈ s, assemble (B i) U) ∧
      mass D ≤ ∑ i ∈ s, mass (B i) :=
  ⟨∑ i ∈ s, B i, assemble_sum s B, mass_sum_le s B⟩

end ProjectiveTwistorEinsteinGerms.ABCAssemblyLinear
end
