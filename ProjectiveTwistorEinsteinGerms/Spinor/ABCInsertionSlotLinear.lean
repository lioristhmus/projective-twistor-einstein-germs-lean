module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicFreeFactorExtension
public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCInsertionSlotLinear

open FixedTangent Spinor MvPolynomial ActualABCAssembly ABCAtomicMass
open FixedValenceDiagram FixedValenceAtomicMass AtomicFreeFactorExtension
open BiTensorDiagonal BiTensorDifferentiation BiTensorSeparation TensorAverageAdjoint
open TensorUpperIsometry BiOpeningAlgebra BiSpinSwap

private def lowerL (a : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly where
  toFun P := lowerLeft P a
  map_add' P Q := by
    unfold lowerLeft
    split_ifs <;> simp only [mul_add, neg_add]
  map_smul' z P := by
    unfold lowerLeft
    split_ifs <;> simp only [mul_smul_comm, smul_neg, RingHom.id_apply]

private def lowerR (a : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly where
  toFun P := lowerRight P a
  map_add' P Q := by
    unfold lowerRight
    split_ifs <;> simp only [mul_add, neg_add]
  map_smul' z P := by
    unfold lowerRight
    split_ifs <;> simp only [mul_smul_comm, smul_neg, RingHom.id_apply]

private def polyRaw (n m : ℕ) (a : Index) :
    (MixedInput ℂ n (m + 2) × MixedInput ℂ (n + 2) m × MixedInput ℂ n m) →ₗ[ℂ] BiPoly :=
  ((lowerL a.1).comp ((rightNormalizedLinear (m + 2) [a.2]).comp
    (jointLinear n (m + 2)))).comp (LinearMap.fst ℂ _ _) +
  ((lowerR a.2).comp ((leftNormalized (n + 2) [a.1]).comp
    (jointLinear (n + 2) m))).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) +
  ((lowerL a.1).comp ((lowerR a.2).comp (jointLinear n m))).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))

private theorem polyRaw_apply (n m : ℕ) (a : Index)
    (T : MixedInput ℂ n (m + 2) × MixedInput ℂ (n + 2) m × MixedInput ℂ n m) :
    polyRaw n m a T = jointDiagonal (n + 1) (m + 1)
      (restoreA n m T.1 a + restoreB n m T.2.1 a + restoreC n m T.2.2 a) := by
  simp only [polyRaw, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, lowerL, lowerR,
    rightNormalizedLinear_apply, jointLinear_apply]
  simp only [joint_add, restoreA, restoreB, restoreC, TensorLowerNorm.joint_lower,
    TensorRightLowerNorm.joint_rightLower, joint_rightUpper, joint_leftUpper,
    lowerLeft, lowerRight]
  rfl

/-- The ORIGINAL raw ABC restoration, read through the faithful joint
polynomial, is complex-linear on arbitrary full stripped tensors. -/
def restorationLinear (n m : ℕ) (a : Index) :
    (MixedInput ℂ n (m + 2) × MixedInput ℂ (n + 2) m × MixedInput ℂ n m) →ₗ[ℂ] BiPoly where
  toFun T := jointDiagonal (n + 1) (m + 1)
    (restoreA n m T.1 a + restoreB n m T.2.1 a + restoreC n m T.2.2 a)
  map_add' U V := by
    rw [← polyRaw_apply, ← polyRaw_apply, ← polyRaw_apply]
    exact (polyRaw n m a).map_add U V
  map_smul' z U := by
    rw [← polyRaw_apply, ← polyRaw_apply]
    exact (polyRaw n m a).map_smul z U

/-- The SAME actual coefficient map, linear at ONE original position,
with all original spectators fixed. -/
def positionLinear {a : ℕ} {P Q : Fin (a + 1) → ℕ} {n m : ℕ}
    (v : Fin (a + 1)) (B : CoefficientMap P Q n m)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i))) :
    MixedInput ℂ (P v) (Q v) →ₗ[ℂ] MixedInput ℂ n m :=
  B.toLinearMap (insertFamily P Q v (P v) (Q v) rfl rfl 0 V) v

theorem positionLinear_apply {a : ℕ} {P Q : Fin (a + 1) → ℕ} {n m : ℕ}
    (v : Fin (a + 1)) (B : CoefficientMap P Q n m)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (W : MixedInput ℂ (P v) (Q v)) :
    positionLinear v B V W = B (insertFamily P Q v (P v) (Q v) rfl rfl W V) := by
  change B (Function.update (insertFamily P Q v (P v) (Q v) rfl rfl 0 V) v W) = _
  apply congrArg B
  exact Fin.update_insertNth v _ _ _

/-- Original restored ABC outer coefficient is linear in the complete
tensor inserted at its specified position, without a supplied field. -/
def outerAt {a : ℕ} {P Q : Fin (a + 1) → ℕ} {n m : ℕ}
    (v : Fin (a + 1)) (B : Blocks P Q n m)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i))) (a : Index) :
    MixedInput ℂ (P v) (Q v) →ₗ[ℂ] BiPoly :=
  (restorationLinear n m a).comp
    ((positionLinear v B.1.val V).prod
      ((positionLinear v B.2.1.val V).prod (positionLinear v B.2.2.val V)))

theorem outerAt_apply {a : ℕ} {P Q : Fin (a + 1) → ℕ} {n m : ℕ}
    (v : Fin (a + 1)) (B : Blocks P Q n m)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i))) (a : Index)
    (W : MixedInput ℂ (P v) (Q v)) :
    outerAt v B V a W = jointDiagonal (n + 1) (m + 1)
      (assemble B (insertFamily P Q v (P v) (Q v) rfl rfl W V) a) := by
  change jointDiagonal (n + 1) (m + 1)
    (restoreA n m (positionLinear v B.1.val V W) a +
      restoreB n m (positionLinear v B.2.1.val V W) a +
      restoreC n m (positionLinear v B.2.2.val V W) a) = _
  rw [positionLinear_apply, positionLinear_apply, positionLinear_apply]
  rfl

end ProjectiveTwistorEinsteinGerms.ABCInsertionSlotLinear
end
