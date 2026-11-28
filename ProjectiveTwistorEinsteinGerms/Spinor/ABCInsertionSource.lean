module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCInsertionSlotLinear
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAssemblyLinear
public import ProjectiveTwistorEinsteinGerms.Spinor.OuterPairRepresentationCore

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCInsertionSource

open FixedTangent Spinor MvPolynomial ActualABCAssembly ABCAtomicMass ABCAssemblyLinear
open FixedValenceDiagram FixedValenceAtomicMass ActualContractionTensor AtomicFreeFactorExtension
open DiagramBlockEmbedding OuterPairRepresentationCore TensorAverageAdjoint
open BiTensorDiagonal BiTensorDifferentiation TensorUpperIsometry ABCInsertionSlotLinear
open scoped BigOperators

private theorem bilinear_sum {M N V : Type*}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
    [AddCommMonoid V] [Module ℂ V]
    (F : M →ₗ[ℂ] N →ₗ[ℂ] V) (B : Fin 3 → M) (D : Fin 3 → N) :
    F (∑ i, B i) (∑ j, D j) = ∑ i, ∑ j, F (B i) (D j) := by
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  exact Finset.sum_comm

/-- The ORIGINAL three coefficient parts; the original spans, order
and raw restorations are retained. -/
def part {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) (i : Fin 3) :
    Blocks p q n m := ![(B.1, 0, 0), (0, B.2.1, 0), (0, 0, B.2.2)] i

theorem sum_part {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) :
    (∑ i : Fin 3, part B i) = B := by
  apply Prod.ext
  · simp [part, Fin.sum_univ_succ]
  · apply Prod.ext <;> simp [part, Fin.sum_univ_succ]

def rawBlock {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (i : Fin 3) : Index → MixedInput ℂ (n + 1) (m + 1) :=
  ![restoreA n m (B.1.val U), restoreB n m (B.2.1.val U), restoreC n m (B.2.2.val U)] i

private theorem joint_zero (n m : ℕ) : jointDiagonal n m (0 : MixedInput ℂ n m) = 0 := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_zero

private theorem restoreA_zero (n m : ℕ) (a : Index) : restoreA n m 0 a = 0 := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  simp [restoreA, TensorLowerNorm.joint_lower, joint_rightUpper, joint_zero,
    rightNormalized, rightWordDerivative]

private theorem restoreB_zero (n m : ℕ) (a : Index) : restoreB n m 0 a = 0 := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  simp [restoreB, TensorRightLowerNorm.joint_rightLower, joint_leftUpper, joint_zero]

private theorem restoreC_zero (n m : ℕ) (a : Index) : restoreC n m 0 a = 0 := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  simp [restoreC, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower, joint_zero]

theorem assemble_part {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (i : Fin 3) :
    assemble (part B i) U = rawBlock B U i := by
  fin_cases i <;> funext a <;>
    simp [part, rawBlock, assemble, restoreA_zero, restoreB_zero, restoreC_zero]

section

variable {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (p q : Fin b → ℕ)
variable (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
variable (U : Inputs P Q v p q) (z : Index)

/-- Literal ORIGINAL coefficient-one free-index sum of insertion into
ONE specified slot of the full restored outer ABC coefficient. -/
def insertionSource (B : Blocks P Q n m) (D : Blocks p q k l) : BiPoly :=
  ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * jointDiagonal (n + 1) (m + 1)
    (assemble B (insertFamily P Q v (k + 1) (l + 1) hp hq
      (assemble D (innerInputs _ _ p q U) (c, d)) (externalInputs _ _ p q U)) z)

private def weightLinear (c d : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly where
  toFun R := C (X c) * X d * R
  map_add' R S := mul_add _ R S
  map_smul' t R := by simp only [mul_smul_comm, RingHom.id_apply]

private def innerFormula (B : Blocks P Q n m) : Blocks p q k l →ₗ[ℂ] BiPoly :=
  ∑ c : SpinIndex, ∑ d : SpinIndex,
    (weightLinear c d).comp ((outerAt v B (externalInputs _ _ p q U) z).comp
      ((castLinear hp.symm hq.symm).comp
        ((LinearMap.proj (c, d)).comp (assembleLinear (innerInputs _ _ p q U)))))

private theorem innerFormula_apply (B : Blocks P Q n m) (D : Blocks p q k l) :
    innerFormula P Q v p q n m k l hp hq U z B D =
      insertionSource P Q v p q n m k l hp hq U z B D := by
  simp only [innerFormula, insertionSource, LinearMap.sum_apply, LinearMap.comp_apply, castLinear_apply]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  change C (X c) * X d * outerAt v B (externalInputs _ _ p q U) z
    (castTensor hp.symm hq.symm (assemble D (innerInputs _ _ p q U) (c, d))) = _
  rw [outerAt_apply]
  rfl

def innerSourceLinear (B : Blocks P Q n m) : Blocks p q k l →ₗ[ℂ] BiPoly where
  toFun D := insertionSource P Q v p q n m k l hp hq U z B D
  map_add' D E := by
    rw [← innerFormula_apply, ← innerFormula_apply, ← innerFormula_apply]
    exact (innerFormula P Q v p q n m k l hp hq U z B).map_add D E
  map_smul' t D := by
    rw [← innerFormula_apply, ← innerFormula_apply]
    exact (innerFormula P Q v p q n m k l hp hq U z B).map_smul t D

/-- COMPLEX bilinearity of the actual original insertion source in
both original ABC coefficients, derived from their actual maps. -/
def bilinearSource : Blocks P Q n m →ₗ[ℂ] Blocks p q k l →ₗ[ℂ] BiPoly where
  toFun B := innerSourceLinear P Q v p q n m k l hp hq U z B
  map_add' B E := by
    apply LinearMap.ext
    intro D
    change insertionSource P Q v p q n m k l hp hq U z (B + E) D =
      insertionSource P Q v p q n m k l hp hq U z B D +
        insertionSource P Q v p q n m k l hp hq U z E D
    have hB : ∀ V : ∀ i, MixedInput ℂ (P i) (Q i),
        assemble (B + E) V = assemble B V + assemble E V :=
      fun V => (assembleLinear V).map_add B E
    simp only [insertionSource, hB, Pi.add_apply, joint_add, mul_add, Finset.sum_add_distrib]
  map_smul' t B := by
    apply LinearMap.ext
    intro D
    change insertionSource P Q v p q n m k l hp hq U z (t • B) D =
      t • insertionSource P Q v p q n m k l hp hq U z B D
    have hB : ∀ V : ∀ i, MixedInput ℂ (P i) (Q i),
        assemble (t • B) V = t • assemble B V :=
      fun V => (assembleLinear V).map_smul t B
    simp only [insertionSource, hB, Pi.smul_apply, joint_smul,
      mul_smul_comm, Finset.smul_sum]

theorem bilinearSource_apply (B : Blocks P Q n m) (D : Blocks p q k l) :
    bilinearSource P Q v p q n m k l hp hq U z B D =
      insertionSource P Q v p q n m k l hp hq U z B D := rfl

theorem nine_sources (B : Blocks P Q n m) (D : Blocks p q k l) :
    insertionSource P Q v p q n m k l hp hq U z B D =
      ∑ i : Fin 3, ∑ j : Fin 3,
        insertionSource P Q v p q n m k l hp hq U z (part B i) (part D j) := by
  have h := bilinear_sum (bilinearSource P Q v p q n m k l hp hq U z) (part B) (part D)
  simpa only [sum_part, bilinearSource_apply] using h

/-- The original insertion of the literal raw i-th outer and j-th
inner ABC blocks, in the same order and common input family. -/
def rawSource (B : Blocks P Q n m) (D : Blocks p q k l) (i j : Fin 3) : BiPoly :=
  ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * jointDiagonal (n + 1) (m + 1)
    (rawBlock B (insertFamily P Q v (k + 1) (l + 1) hp hq
      (rawBlock D (innerInputs _ _ p q U) j (c, d)) (externalInputs _ _ p q U)) i z)

theorem part_source_eq_raw (B : Blocks P Q n m) (D : Blocks p q k l) (i j : Fin 3) :
    insertionSource P Q v p q n m k l hp hq U z (part B i) (part D j) =
      rawSource P Q v p q n m k l hp hq U z B D i j := by
  simp only [insertionSource, rawSource, assemble_part]

/-- Exact nine-term expansion of the ORIGINAL full insertion source;
no source equation, linearity field, or arity factor is supplied. -/
theorem nine_raw_sources (B : Blocks P Q n m) (D : Blocks p q k l) :
    insertionSource P Q v p q n m k l hp hq U z B D =
      ∑ i : Fin 3, ∑ j : Fin 3, rawSource P Q v p q n m k l hp hq U z B D i j := by
  simpa only [part_source_eq_raw] using nine_sources P Q v p q n m k l hp hq U z B D

end
end ProjectiveTwistorEinsteinGerms.ABCInsertionSource
end
