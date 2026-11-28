module

public import ProjectiveTwistorEinsteinGerms.Spinor.ChosenOpeningWeightedABC
public import ProjectiveTwistorEinsteinGerms.Spinor.OppositeOuterWeightedABC
public import ProjectiveTwistorEinsteinGerms.Spinor.ChosenBothLowerWeightedABC
public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerWeightedABC
public import ProjectiveTwistorEinsteinGerms.Spinor.CommonInsertedInputs
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCInsertionWitnessSum
public import ProjectiveTwistorEinsteinGerms.Spinor.BBRestoredPrefix
public import ProjectiveTwistorEinsteinGerms.Spinor.RestoredCPrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualNineInsertionWitnesses

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor
open FixedValenceDiagram FixedValenceAtomicMass ActualABCAssembly FixedValenceOpeningAtoms
open DiagramBlockEmbedding OuterPairRepresentationCore TensorUpperIsometry AtomicFreeFactorExtension
open ABCAtomicMass ABCInsertionSource
open scoped BigOperators

/-- Equality-only transport of an original output span. -/
def castSpan {b : ℕ} {p q : Fin b → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (B : diagramSpan p q n m) : diagramSpan p q n' m' := by
  cases hn
  cases hm
  exact B

theorem castSpan_apply {b : ℕ} {p q : Fin b → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (B : diagramSpan p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    (castSpan hn hm B).val U = castTensor hn hm (B.val U) := by
  cases hn
  cases hm
  rfl

theorem castSpan_mass {b : ℕ} {p q : Fin b → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (B : diagramSpan p q n m) :
    atomicMass (castSpan hn hm B) = atomicMass B := by
  cases hn
  cases hm
  rfl

/-- The original inner A restoration at the original position. -/
theorem insert_A {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (W : MixedInput ℂ k (l + 2))
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (c d : SpinIndex) :
    insertFamily P Q v (k + 1) (Q v) hp rfl
      (TensorLowerNorm.lower k (Q v) (rightUpper k (Q v)
        (castTensor rfl (by omega : l + 2 = Q v + 1) W) d) c) V =
      insertFamily P Q v (k + 1) (l + 1) hp hq (restoreA k l W (c, d)) V := by
  funext j
  apply joint_diagonal_injective _ _
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [insert_joint_same, insert_joint_same]
    simp only [restoreA, TensorLowerNorm.joint_lower, joint_rightUpper, joint_castTensor]
    rw [hq]
  · rw [insert_joint_other, insert_joint_other]

theorem insert_B {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (W : MixedInput ℂ (k + 2) l)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (c d : SpinIndex) :
    insertFamily P Q v (P v) (l + 1) rfl hq
      (TensorRightLowerNorm.rightLower (P v) l (leftUpper (P v) l
        (castTensor (by omega : k + 2 = P v + 1) rfl W) c) d) V =
      insertFamily P Q v (k + 1) (l + 1) hp hq (restoreB k l W (c, d)) V := by
  funext j
  apply joint_diagonal_injective _ _
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [insert_joint_same, insert_joint_same]
    simp only [restoreB, TensorRightLowerNorm.joint_rightLower, joint_leftUpper, joint_castTensor]
    rw [hp]
  · rw [insert_joint_other, insert_joint_other]

theorem insert_C {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1) (W : MixedInput ℂ k l)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (c d : SpinIndex) :
    insertFamily P Q v (k + 1) (Q v) hp rfl
      (TensorLowerNorm.lower k (Q v)
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c) V =
      insertFamily P Q v (k + 1) (l + 1) hp hq (restoreC k l W (c, d)) V := by
  funext j
  apply joint_diagonal_injective _ _
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [insert_joint_same, insert_joint_same]
    simp only [restoreC, TensorLowerNorm.joint_lower, joint_castTensor]
  · rw [insert_joint_other, insert_joint_other]


private theorem raw_A {b : ℕ} {p q : Fin b → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    rawBlock B U 0 = restoreA n m (B.1.val U) := rfl

private theorem raw_B {b : ℕ} {p q : Fin b → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    rawBlock B U 1 = restoreB n m (B.2.1.val U) := rfl

private theorem raw_C {b : ℕ} {p q : Fin b → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    rawBlock B U 2 = restoreC n m (B.2.2.val U) := rfl

private theorem left_back {a : ℕ} (P : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (K L : ℕ)
    (W : MixedInput ℂ (Function.update P v K v) L) :
    MixedLowerReplacement.innerLeft P v K L
      (castTensor (Function.update_self v K P) rfl W) = W := by
  apply joint_diagonal_injective _ _
  simp only [MixedLowerReplacement.innerLeft, joint_castTensor]

private theorem right_back {a : ℕ} (Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (K L : ℕ)
    (W : MixedInput ℂ K (Function.update Q v L v)) :
    MixedLowerReplacement.innerRight Q v K L
      (castTensor rfl (Function.update_self v L Q) W) = W := by
  apply joint_diagonal_injective _ _
  simp only [MixedLowerReplacement.innerRight, joint_castTensor]

open MvPolynomial BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open SpecifiedRawLowerInputs SpecifiedComposedInputs CommonInsertedInputs
open ActualChosenFactorTransfer ActualUpperInputComposition ActualOutputABCDecomposition
open ActualFirstOpening ActualPrimedReplacement MixedLowerReplacement

private theorem A_final (n m : ℕ) (F : Index → MixedInput ℂ n (m + 2))
    (T : SpinIndex → MixedInput ℂ (n + 1) (m + 2)) (z : Index)
    (h : jointDiagonal (n + 1) (m + 2) (T z.2) = transferRight (m + 2)
      (fun d => contractLeft (fun c => jointDiagonal n (m + 2) (F (c, d)))) z.2) :
    jointDiagonal (n + 2) (m + 2) (leftLowerOutput (n + 1) (m + 1) T z) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreA n m (F (c, d)) z) := by
  rw [ABCRestoredPrefix.A_prefix n m F z]
  change jointDiagonal (n + 2) (m + 2)
    (TensorLowerNorm.lower (n + 1) (m + 2) (T z.2) z.1) = _
  rw [TensorLowerNorm.joint_lower]
  change lowerLeft (jointDiagonal (n + 1) (m + 2) (T z.2)) z.1 = _
  rw [h]

private theorem B_final (n m : ℕ) (F : Index → MixedInput ℂ (n + 2) m)
    (T : SpinIndex → MixedInput ℂ (n + 2) (m + 1)) (z : Index)
    (h : jointDiagonal (n + 2) (m + 1) (T z.1) = transferLeft (n + 2)
      (fun c => contractRight (fun d => jointDiagonal (n + 2) m (F (c, d)))) z.1) :
    jointDiagonal (n + 2) (m + 2) (rightLowerOutput (n + 1) (m + 1) T z) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreB n m (F (c, d)) z) := by
  rw [BBRestoredPrefix.B_prefix n m F z]
  change jointDiagonal (n + 2) (m + 2)
    (TensorRightLowerNorm.rightLower (n + 2) (m + 1) (T z.1) z.2) = _
  rw [TensorRightLowerNorm.joint_rightLower]
  change lowerRight (jointDiagonal (n + 2) (m + 1) (T z.1)) z.2 = _
  rw [h]

section
variable {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
variable (p q : Fin b → ℕ) (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
variable (B : Blocks P Q n m) (D : Blocks p q k l) (t : ℕ)

/-- Actual A/A cell for arbitrary full original ABC coefficients. -/
theorem cell_AA (hbudget : edgeBudget P Q n (m + 2) ≤ 1)
    (ht : 0 < t) (htk : t ≤ k + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 0 0) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.1 * atomicMass D.1 := by
  let C₀ := castSpan (Function.update_self v k P).symm
    (by omega : l + 2 = Q v + 1) D.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    ChosenOpeningWeightedABC.left_exists P Q v p q k n (m + 1) hp hbudget B.1 C₀
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k (Q v + 1) p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k (Q v + 1) p q U
    rw [hE V]
    let W := castTensor (Function.update_self v k P) rfl (C₀.val (innerInputs _ _ p q V))
    have h := hs (oldBase P Q v k (Q v + 1) p q V) W z.2
    dsimp only [W] at h
    rw [leftBase, left_back] at h
    have hfull : jointDiagonal (n + 2) (m + 2) (assemble T V z) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreA n m (B.1.val
            (lowerReplacement P Q (oldBase P Q v k (Q v + 1) p q V) v k hp
              (rightUpper k (Q v) W d) c)) z) := by
      rw [he V]
      exact A_final n m
        (fun cd => B.1.val (lowerReplacement P Q (oldBase P Q v k (Q v + 1) p q V)
          v k hp (rightUpper k (Q v) W cd.2) cd.1))
        (transferTensorRight (n + 1) (m + 1)
          (rightTensorFamily (Function.update P v k) Q v p q (n + 1) (m + 2) S.val C₀.val V)) z h
    simp only [oldBase, lower_left_insert] at hfull
    refine hfull.trans ?_
    simp only [rawSource, rawBlock, Matrix.cons_val_zero]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : W = castTensor rfl (by omega : l + 2 = Q v + 1)
        (D.1.val (innerInputs _ _ p q (toCommon P Q v k (Q v + 1) p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [W, C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_A P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk)

theorem cell_BB (hbudget : edgeBudget P Q (n + 2) m ≤ 1)
    (ht : 0 < t) (htl : t ≤ l + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 1 1) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.1 * atomicMass D.2.1 := by
  let C₀ := castSpan (by omega : k + 2 = P v + 1)
    (Function.update_self v l Q).symm D.2.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    ChosenOpeningWeightedABC.right_exists P Q v p q l (n + 1) m hq hbudget B.2.1 C₀
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v (P v + 1) l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v (P v + 1) l p q U
    rw [hE V]
    let W := castTensor rfl (Function.update_self v l Q) (C₀.val (innerInputs _ _ p q V))
    have h := hs (oldBase P Q v (P v + 1) l p q V) W z.1
    dsimp only [W] at h
    rw [rightBase, right_back] at h
    have hfull : jointDiagonal (n + 2) (m + 2) (assemble T V z) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreB n m (B.2.1.val
            (lowerReplacementRight P Q (oldBase P Q v (P v + 1) l p q V) v l hq
              (leftUpper (P v) l W c) d)) z) := by
      rw [he V]
      exact B_final n m
        (fun cd => B.2.1.val (lowerReplacementRight P Q (oldBase P Q v (P v + 1) l p q V)
          v l hq (leftUpper (P v) l W cd.1) cd.2))
        (transferTensorLeft (n + 1) (m + 1)
          (leftTensorFamily P (Function.update Q v l) v p q (n + 2) (m + 1) S.val C₀.val V)) z h
    simp only [oldBase, lower_right_insert] at hfull
    refine hfull.trans ?_
    simp only [rawSource, rawBlock, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : W = castTensor (by omega : k + 2 = P v + 1) rfl
        (D.2.1.val (innerInputs _ _ p q (toCommon P Q v (P v + 1) l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [W, C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_B P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htl)

end


open FixedValenceOpeningAtoms DoubleLowerOutputProjection
private theorem fold_right_left (F : SpinIndex → SpinIndex → BiPoly) :
    contractRight (fun d => contractLeft (fun c => F c d)) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * F c d := by
  simp [contractRight, contractLeft, Fin.sum_univ_two]
  ring

private theorem fold_left_right (F : SpinIndex → SpinIndex → BiPoly) :
    contractLeft (fun c => contractRight (fun d => F c d)) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * F c d := by
  simp [contractRight, contractLeft, Fin.sum_univ_two]
  ring

private theorem prefix_of_joint (n m : ℕ) (F : Index → MixedInput ℂ n m)
    (S : MixedInput ℂ (n + 1) (m + 1)) (a : Index)
    (h : jointDiagonal (n + 1) (m + 1) S =
      ∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * jointDiagonal n m (F (c, d))) :
    jointDiagonal (n + 2) (m + 2) (lowerBoth (n + 1) (m + 1) S a.1 a.2) =
      ∑ c : SpinIndex, ∑ d : SpinIndex,
        C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreC n m (F (c, d)) a) := by
  rw [RestoredCPrefix.C_prefix n m F a]
  simp only [lowerBoth, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower]
  change lowerLeft (lowerRight (jointDiagonal (n + 1) (m + 1) S) a.2) a.1 = _
  rw [h]


section
variable {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
variable (p q : Fin b → ℕ) (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
variable (B : Blocks P Q n m) (D : Blocks p q k l) (t : ℕ)

/-- Actual AB cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_AB (hbudget : edgeBudget P Q n (m + 2) ≤ 1)
    (ht : 0 < t) (htl : t ≤ l + 1) (htN : t + 1 ≤ m + 2) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 0 1) ∧
      mass E ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.1 * atomicMass D.2.1 := by
  let C₀ : diagramSpan p q (Function.update P v (P v + 1) v) l := castSpan (by simp only [Function.update_self]; omega) (rfl) D.2.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    OppositeOuterWeightedABC.right_after_left_shift P Q v p q l n (m + 1) hq hbudget B.1 C₀
  have hlocal : ∀ (U : Inputs (Function.update P v (P v + 1)) (Function.update Q v l) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
            jointDiagonal (n + 1) (m + 1) (restoreA n m (B.1.val
              (insertFamily P Q v (P v) (l + 1) rfl hq
                (TensorRightLowerNorm.rightLower (P v) l (TensorUpperIsometry.leftUpper (P v) l
                  (castTensor (Function.update_self v (P v + 1) P) rfl
                    (C₀.val (innerInputs _ _ p q U))) c) d)
                (oldExternal P Q v (P v + 1) l p q U))) a) := by
    intro U a
    let W := castTensor (Function.update_self v (P v + 1) P) rfl (C₀.val (innerInputs _ _ p q U))
    let F : Index → MixedInput ℂ n (m + 2) := fun cd => B.1.val
      (lowerReplacementRight P Q (oldBase P Q v (P v + 1) l p q U) v l hq
        (TensorUpperIsometry.leftUpper (P v) l W cd.1) cd.2)
    have h := hs (oldBase P Q v (P v + 1) l p q U) W
    dsimp only [W] at h
    rw [leftBase, left_back] at h
    simp only [lower_right_insert] at h
    change ∀ d, jointDiagonal (n + 1) (m + 2)
      (ActualRawLowerComposition.rightTensorFamily (Function.update P v (P v + 1)) Q
        v p q l (n + 1) (m + 2) hq S.val C₀.val U d) =
        contractLeft (fun c => jointDiagonal n (m + 2) (F (c, d))) at h
    have ht : jointDiagonal (n + 1) (m + 2)
        (transferTensorRight (n + 1) (m + 1)
          (ActualRawLowerComposition.rightTensorFamily (Function.update P v (P v + 1)) Q
            v p q l (n + 1) (m + 2) hq S.val C₀.val U) a.2) =
        transferRight (m + 2) (fun d => contractLeft (fun c => jointDiagonal n (m + 2) (F (c, d)))) a.2 := by
      rw [transferTensorRight_joint]
      exact congrArg (fun G => transferRight (m + 2) G a.2) (funext h)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreA n m (F (c, d)) a) := by
      rw [he U]
      exact A_final n m F _ a ht
    dsimp only [F, W] at hfull
    simpa only [oldBase, lower_right_insert] using hfull
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v (P v + 1) l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v (P v + 1) l p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_A, raw_B]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : castTensor (Function.update_self v (P v + 1) P) rfl (C₀.val (innerInputs _ _ p q V)) =
        castTensor (by omega : k + 2 = P v + 1) rfl (D.2.1.val (innerInputs _ _ p q (toCommon P Q v (P v + 1) l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_B P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htl htN)

/-- Actual BA cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_BA (hbudget : edgeBudget P Q (n + 2) m ≤ 1)
    (ht : 0 < t) (htk : t ≤ k + 1) (htN : t + 1 ≤ n + 2) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 1 0) ∧
      mass E ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.1 * atomicMass D.1 := by
  let C₀ : diagramSpan p q k (Function.update Q v (Q v + 1) v) := castSpan (rfl) (by simp only [Function.update_self]; omega) D.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    OppositeOuterWeightedABC.left_after_right_shift P Q v p q k (n + 1) m hp hbudget B.2.1 C₀
  have hlocal : ∀ (U : Inputs (Function.update P v k) (Function.update Q v (Q v + 1)) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
            jointDiagonal (n + 1) (m + 1) (restoreB n m (B.2.1.val
              (insertFamily P Q v (k + 1) (Q v) hp rfl
                (TensorLowerNorm.lower k (Q v) (TensorUpperIsometry.rightUpper k (Q v)
                  (castTensor rfl (Function.update_self v (Q v + 1) Q)
                    (C₀.val (innerInputs _ _ p q U))) d) c)
                (oldExternal P Q v k (Q v + 1) p q U))) a) := by
    intro U a
    let W := castTensor rfl (Function.update_self v (Q v + 1) Q) (C₀.val (innerInputs _ _ p q U))
    let F : Index → MixedInput ℂ (n + 2) m := fun cd => B.2.1.val
      (lowerReplacement P Q (oldBase P Q v k (Q v + 1) p q U) v k hp
        (TensorUpperIsometry.rightUpper k (Q v) W cd.2) cd.1)
    have h := hs (oldBase P Q v k (Q v + 1) p q U) W
    dsimp only [W] at h
    rw [rightBase, right_back] at h
    simp only [lower_left_insert] at h
    change ∀ c, jointDiagonal (n + 2) (m + 1)
      (ActualRawLowerComposition.leftTensorFamily P (Function.update Q v (Q v + 1))
        v p q k (n + 2) (m + 1) hp S.val C₀.val U c) =
        contractRight (fun d => jointDiagonal (n + 2) m (F (c, d))) at h
    have ht : jointDiagonal (n + 2) (m + 1)
        (transferTensorLeft (n + 1) (m + 1)
          (ActualRawLowerComposition.leftTensorFamily P (Function.update Q v (Q v + 1))
            v p q k (n + 2) (m + 1) hp S.val C₀.val U) a.1) =
        transferLeft (n + 2) (fun c => contractRight (fun d => jointDiagonal (n + 2) m (F (c, d)))) a.1 := by
      rw [transferTensorLeft_joint]
      exact congrArg (fun G => transferLeft (n + 2) G a.1) (funext h)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreB n m (F (c, d)) a) := by
      rw [he U]
      exact B_final n m F _ a ht
    dsimp only [F, W] at hfull
    simpa only [oldBase, lower_left_insert] using hfull
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k (Q v + 1) p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k (Q v + 1) p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_A, raw_B]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : castTensor rfl (Function.update_self v (Q v + 1) Q) (C₀.val (innerInputs _ _ p q V)) =
        castTensor rfl (by omega : l + 2 = Q v + 1) (D.1.val (innerInputs _ _ p q (toCommon P Q v k (Q v + 1) p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_A P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk htN)

/-- Actual AC cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_AC (hbudget : edgeBudget P Q n (m + 2) ≤ 1)
    (ht : 0 < t) (htk : t ≤ k + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 0 2) ∧
      mass E ≤ (24 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.1 * atomicMass D.2.2 := by
  let C₀ : diagramSpan p q (Function.update P v k v) l := castSpan ((Function.update_self v k P).symm) (rfl) D.2.2
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    ChosenBothLowerWeightedABC.left_exists P Q v p q k l n (m + 1) hp hq hbudget B.1 C₀
  have hlocal : ∀ (U : Inputs (Function.update P v k) (Function.update Q v l) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
            jointDiagonal (n + 1) (m + 1) (restoreA n m (B.1.val
              (insertFamily P Q v (k + 1) (l + 1) hp hq
                (restoreC k l (castTensor (Function.update_self v k P) rfl
                  (C₀.val (innerInputs _ _ p q U))) (c, d)) (oldExternal P Q v k l p q U))) a) := by
    intro U a
    let W := castTensor (Function.update_self v k P) rfl (C₀.val (innerInputs _ _ p q U))
    let F : Index → MixedInput ℂ n (m + 2) := fun cd => B.1.val
      (lowerReplacement P Q (oldBase P Q v k l p q U) v k hp
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W cd.2)) cd.1)
    have h := hs (oldBase P Q v k l p q U) W a.2
    dsimp only [W] at h
    rw [leftBase, left_back] at h
    simp only [lower_right_insert] at h
    change jointDiagonal (n + 1) (m + 2)
      (transferTensorRight (n + 1) (m + 1)
        (ActualRawLowerComposition.rightTensorFamily (Function.update P v k) Q
          v p q l (n + 1) (m + 2) hq S.val C₀.val U) a.2) =
        transferRight (m + 2) (fun d => contractLeft (fun c => jointDiagonal n (m + 2) (F (c, d)))) a.2 at h
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreA n m (F (c, d)) a) := by
      rw [he U]
      exact A_final n m F _ a h
    dsimp only [F] at hfull
    simp only [oldBase, lower_left_insert] at hfull
    refine hfull.trans ?_
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [insert_C P Q v k l hp hq W (oldExternal P Q v k l p q U) c d]
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k l p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_A, raw_C]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : castTensor (Function.update_self v k P) rfl (C₀.val (innerInputs _ _ p q V)) =
         (D.2.2.val (innerInputs _ _ p q (toCommon P Q v k l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk)

/-- Actual BC cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_BC (hbudget : edgeBudget P Q (n + 2) m ≤ 1)
    (ht : 0 < t) (htk : t ≤ k + 1) (htN : t + 1 ≤ n + 2) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 1 2) ∧
      mass E ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.1 * atomicMass D.2.2 := by
  let C₀ : diagramSpan p q k (Function.update Q v l v) := castSpan (rfl) ((Function.update_self v l Q).symm) D.2.2
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    OppositeOuterWeightedABC.left_after_right_open P Q v p q k l (n + 1) m hp hq hbudget B.2.1 C₀
  have hlocal : ∀ (U : Inputs (Function.update P v k) (Function.update Q v l) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
            jointDiagonal (n + 1) (m + 1) (restoreB n m (B.2.1.val
              (insertFamily P Q v (k + 1) (l + 1) hp hq
                (restoreC k l (castTensor rfl (Function.update_self v l Q)
                  (C₀.val (innerInputs _ _ p q U))) (c, d)) (oldExternal P Q v k l p q U))) a) := by
    intro U a
    let W := castTensor rfl (Function.update_self v l Q) (C₀.val (innerInputs _ _ p q U))
    let F : Index → MixedInput ℂ (n + 2) m := fun cd => B.2.1.val
      (lowerReplacement P Q (oldBase P Q v k l p q U) v k hp
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W cd.2)) cd.1)
    have h := hs (oldBase P Q v k l p q U) W
    dsimp only [W] at h
    rw [rightBase, right_back] at h
    simp only [lower_left_insert] at h
    change ∀ c, jointDiagonal (n + 2) (m + 1)
      (ActualRawLowerComposition.leftTensorFamily P (Function.update Q v l)
        v p q k (n + 2) (m + 1) hp S.val C₀.val U c) =
        contractRight (fun d => jointDiagonal (n + 2) m (F (c, d))) at h
    have ht : jointDiagonal (n + 2) (m + 1)
        (transferTensorLeft (n + 1) (m + 1)
          (ActualRawLowerComposition.leftTensorFamily P (Function.update Q v l)
            v p q k (n + 2) (m + 1) hp S.val C₀.val U) a.1) =
        transferLeft (n + 2) (fun c => contractRight (fun d => jointDiagonal (n + 2) m (F (c, d)))) a.1 := by
      rw [transferTensorLeft_joint]
      exact congrArg (fun G => transferLeft (n + 2) G a.1) (funext h)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex, MvPolynomial.C (X c) * X d *
          jointDiagonal (n + 1) (m + 1) (restoreB n m (F (c, d)) a) := by
      rw [he U]
      exact B_final n m F _ a ht
    dsimp only [F] at hfull
    simp only [oldBase, lower_left_insert] at hfull
    refine hfull.trans ?_
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [insert_C P Q v k l hp hq W (oldExternal P Q v k l p q U) c d]
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k l p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_B, raw_C]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : castTensor rfl (Function.update_self v l Q) (C₀.val (innerInputs _ _ p q V)) =
         (D.2.2.val (innerInputs _ _ p q (toCommon P Q v k l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk htN)

/-- Actual CA cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_CA (hbudget : edgeBudget P Q n m ≤ 2)
    (ht : 0 < t) (htk : t ≤ k + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 2 0) ∧
      mass E ≤ (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.2 * atomicMass D.1 := by
  let C₀ : diagramSpan p q (Function.update P v k v) (Function.update Q v (Q v + 1) v) := castSpan ((Function.update_self v k P).symm) (by simp only [Function.update_self]; omega) D.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    DoubleLowerWeightedABC.left_then_right_shift P Q v k n m hp hbudget B.2.2 p q C₀
  let T : ABCAtomicMass.Blocks _ _ (n + 1) (m + 1) := (0, 0, T)
  have hlocal : ∀ (U : Inputs (Function.update P v k) (Function.update Q v (Q v + 1)) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex,
            MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1)
              (restoreC n m (B.2.2.val (insertFamily P Q v (k + 1) (Q v) hp rfl
                (TensorLowerNorm.lower k (Q v)
                  (TensorUpperIsometry.rightUpper k (Q v)
                    (valueAt P Q v k (Q v + 1) (C₀.val (innerInputs _ _ p q U))) d) c)
                (oldExternal P Q v k (Q v + 1) p q U))) a) := by
    intro U a
    have h := hs (oldBase P Q v k (Q v + 1) p q U)
      (valueAt P Q v k (Q v + 1) (C₀.val (innerInputs _ _ p q U)))
    rw [replace_left_right P Q v k (Q v + 1) p q U (C₀.val (innerInputs _ _ p q U))] at h
    let F : Index → MixedInput ℂ n m := fun cd => B.2.2.val
      (lowerReplacement P Q (oldBase P Q v k (Q v + 1) p q U) v k hp
        (TensorUpperIsometry.rightUpper k (Q v)
          (valueAt P Q v k (Q v + 1) (C₀.val (innerInputs _ _ p q U))) cd.2) cd.1)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex,
          MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreC n m (F (c, d)) a) := by
      rw [he U]
      exact prefix_of_joint n m F _ a
        (h.trans (fold_right_left (fun c d => jointDiagonal n m (F (c, d)))))
    dsimp only [F] at hfull
    simpa only [oldBase, lower_left_insert] using hfull
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k (Q v + 1) p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k (Q v + 1) p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_A, raw_C]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : valueAt P Q v k (Q v + 1) (C₀.val (innerInputs _ _ p q V)) =
        castTensor rfl (by omega : l + 2 = Q v + 1) (D.1.val (innerInputs _ _ p q (toCommon P Q v k (Q v + 1) p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, valueAt, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_A P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk)

/-- Actual CB cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_CB (hbudget : edgeBudget P Q n m ≤ 2)
    (ht : 0 < t) (htl : t ≤ l + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 2 1) ∧
      mass E ≤ (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.2 * atomicMass D.2.1 := by
  let C₀ : diagramSpan p q (Function.update P v (P v + 1) v) (Function.update Q v l v) := castSpan (by simp only [Function.update_self]; omega) ((Function.update_self v l Q).symm) D.2.1
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    DoubleLowerWeightedABC.right_then_left_shift P Q v l n m hq hbudget B.2.2 p q C₀
  let T : ABCAtomicMass.Blocks _ _ (n + 1) (m + 1) := (0, 0, T)
  have hlocal : ∀ (U : Inputs (Function.update P v (P v + 1)) (Function.update Q v l) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex,
            MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1)
              (restoreC n m (B.2.2.val (insertFamily P Q v (P v) (l + 1) rfl hq
                (TensorRightLowerNorm.rightLower (P v) l
                  (TensorUpperIsometry.leftUpper (P v) l
                    (valueAt P Q v (P v + 1) l (C₀.val (innerInputs _ _ p q U))) c) d)
                (oldExternal P Q v (P v + 1) l p q U))) a) := by
    intro U a
    have h := hs (oldBase P Q v (P v + 1) l p q U)
      (valueAt P Q v (P v + 1) l (C₀.val (innerInputs _ _ p q U)))
    rw [replace_right_left P Q v (P v + 1) l p q U (C₀.val (innerInputs _ _ p q U))] at h
    let F : Index → MixedInput ℂ n m := fun cd => B.2.2.val
      (lowerReplacementRight P Q (oldBase P Q v (P v + 1) l p q U) v l hq
        (TensorUpperIsometry.leftUpper (P v) l
          (valueAt P Q v (P v + 1) l (C₀.val (innerInputs _ _ p q U))) cd.1) cd.2)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex,
          MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreC n m (F (c, d)) a) := by
      rw [he U]
      exact prefix_of_joint n m F _ a
        (h.trans (fold_left_right (fun c d => jointDiagonal n m (F (c, d)))))
    dsimp only [F] at hfull
    simpa only [oldBase, lower_right_insert] using hfull
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v (P v + 1) l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v (P v + 1) l p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_B, raw_C]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : valueAt P Q v (P v + 1) l (C₀.val (innerInputs _ _ p q V)) =
        castTensor (by omega : k + 2 = P v + 1) rfl (D.2.1.val (innerInputs _ _ p q (toCommon P Q v (P v + 1) l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, valueAt, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw, insert_B P Q v k l hp hq]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htl)

/-- Actual CC cell; source and mass belong to the SAME constructed coefficient. -/
theorem cell_CC (hbudget : edgeBudget P Q n m ≤ 2)
    (ht : 0 < t) (htk : t ≤ k + 1) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D 2 2) ∧
      mass E ≤ (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.2 * atomicMass D.2.2 := by
  let C₀ : diagramSpan p q (Function.update P v k v) (Function.update Q v l v) := castSpan ((Function.update_self v k P).symm) ((Function.update_self v l Q).symm) D.2.2
  obtain ⟨S, T, he, _, hg, hs⟩ :=
    DoubleLowerWeightedABC.left_then_right_open P Q v k l n m hp hq hbudget B.2.2 p q C₀
  let T : ABCAtomicMass.Blocks _ _ (n + 1) (m + 1) := (0, 0, T)
  have hlocal : ∀ (U : Inputs (Function.update P v k) (Function.update Q v l) v p q) (a : Index),
        jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
          ∑ c : SpinIndex, ∑ d : SpinIndex,
            MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1)
              (restoreC n m (B.2.2.val (insertFamily P Q v (k + 1) (l + 1) hp hq
                (restoreC k l (valueAt P Q v k l (C₀.val (innerInputs _ _ p q U))) (c, d))
                (oldExternal P Q v k l p q U))) a) := by
    intro U a
    have h := hs (oldBase P Q v k l p q U) (valueAt P Q v k l (C₀.val (innerInputs _ _ p q U)))
    rw [replace_left_right P Q v k l p q U (C₀.val (innerInputs _ _ p q U))] at h
    let F : Index → MixedInput ℂ n m := fun cd => B.2.2.val
      (lowerReplacement P Q (oldBase P Q v k l p q U) v k hp
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l
          (valueAt P Q v k l (C₀.val (innerInputs _ _ p q U))) cd.2)) cd.1)
    have hfull : jointDiagonal (n + 2) (m + 2) (ABCAtomicMass.assemble T U a) =
        ∑ c : SpinIndex, ∑ d : SpinIndex,
          MvPolynomial.C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreC n m (F (c, d)) a) := by
      rw [he U]
      exact prefix_of_joint n m F _ a
        (h.trans (fold_right_left (fun c d => jointDiagonal n m (F (c, d)))))
    dsimp only [F] at hfull
    simp only [oldBase, lower_left_insert] at hfull
    refine hfull.trans ?_
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [insert_C P Q v k l hp hq
      (valueAt P Q v k l (C₀.val (innerInputs _ _ p q U)))
      (oldExternal P Q v k l p q U) c d]
  obtain ⟨E, hE, mE⟩ := exists_common_ABC P Q v k l p q T
  refine ⟨E, ?_, ?_⟩
  · intro U z
    obtain ⟨V, rfl⟩ := toCommon_surjective P Q v k l p q U
    rw [hE V]
    refine (hlocal V z).trans ?_
    simp only [rawSource, raw_C]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hw : valueAt P Q v k l (C₀.val (innerInputs _ _ p q V)) =
         (D.2.2.val (innerInputs _ _ p q (toCommon P Q v k l p q V))) := by
      apply joint_diagonal_injective _ _
      simp only [C₀, castSpan_apply, valueAt, joint_castTensor, innerInputs_toCommon]
    rw [oldExternal_toCommon, hw]
  · simpa only [C₀, castSpan_mass] using mE.trans_le (hg t ht htk)

end


section
variable {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
variable (p q : Fin b → ℕ) (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
variable (B : Blocks P Q n m) (D : Blocks p q k l) (t : ℕ)

/-- All nine ORIGINAL raw-source witnesses, actually constructed from
the two full coefficient triples. Only native degree and valence gates
are required; no source, span or cell mass witness is supplied. -/
theorem cells (hA : edgeBudget P Q n (m + 2) ≤ 1)
    (hB : edgeBudget P Q (n + 2) m ≤ 1) (hC : edgeBudget P Q n m ≤ 2)
    (ht : 0 < t) (htk : t ≤ k + 1) (htl : t ≤ l + 1)
    (htN : t + 1 ≤ n + 2) (htM : t + 1 ≤ m + 2) :
    ∀ i j : Fin 3,
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          rawSource P Q v p q n m k l hp hq U z B D i j) ∧
      mass E ≤ ABCNineBlockMass.localLoss i j / ((t + 1 : ℕ) : ℝ) *
        ABCNineBlockMass.rawMass B i * ABCNineBlockMass.rawMass D j := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact cell_AA P Q v p q n m k l hp hq B D t hA ht htk
  · exact cell_AB P Q v p q n m k l hp hq B D t hA ht htl htM
  · exact cell_AC P Q v p q n m k l hp hq B D t hA ht htk
  · exact cell_BA P Q v p q n m k l hp hq B D t hB ht htk htN
  · exact cell_BB P Q v p q n m k l hp hq B D t hB ht htl
  · obtain ⟨E, hs, hm⟩ := cell_BC P Q v p q n m k l hp hq B D t hB ht htk htN
    refine ⟨E, hs, hm.trans ?_⟩
    change (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.1 * atomicMass D.2.2 ≤
      (24 / ((t + 1 : ℕ) : ℝ)) * atomicMass B.2.1 * atomicMass D.2.2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (10 : ℝ) ≤ 24) (by positivity))
        (atomicMass_nonneg B.2.1)) (atomicMass_nonneg D.2.2)
  · exact cell_CA P Q v p q n m k l hp hq B D t hC ht htk
  · exact cell_CB P Q v p q n m k l hp hq B D t hC ht htl
  · exact cell_CC P Q v p q n m k l hp hq B D t hC ht htk

/-- A concrete coefficient for the literal ORIGINAL full specified-slot
insertion, on EVERY common full input, with the SAME raw and Spencer
mass bounds. Native Q membership, inline order and all-position sums
are separate applications of this general coefficient construction. -/
theorem exists_full_insertion (hA : edgeBudget P Q n (m + 2) ≤ 1)
    (hB : edgeBudget P Q (n + 2) m ≤ 1) (hC : edgeBudget P Q n m ≤ 2)
    (ht : 0 < t) (htk : t ≤ k + 1) (htl : t ≤ l + 1)
    (htN : t + 1 ≤ n + 2) (htM : t + 1 ≤ m + 2)
    (hprod : 5 ≤ (n + 2) * (m + 2)) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          insertionSource P Q v p q n m k l hp hq U z B D) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass (ABCSpencerMass.scale E) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  classical
  have h := cells P Q v p q n m k l hp hq B D t hA hB hC ht htk htl htN htM
  let T : Fin 3 → Fin 3 → Blocks (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1) :=
    fun i j => Classical.choose (h i j)
  have hs : ∀ i j (U : Inputs P Q v p q) (z : Index),
      jointDiagonal (n + 2) (m + 2) (assemble (T i j) U z) =
        rawSource P Q v p q n m k l hp hq U z B D i j :=
    fun i j => (Classical.choose_spec (h i j)).1
  have hm : ∀ i j, mass (T i j) ≤
      ABCNineBlockMass.localLoss i j / ((t + 1 : ℕ) : ℝ) *
        ABCNineBlockMass.rawMass B i * ABCNineBlockMass.rawMass D j :=
    fun i j => (Classical.choose_spec (h i j)).2
  exact ABCInsertionWitnessSum.from_cells P Q v p q n m k l hp hq B D t T hs hm hprod

end

end ProjectiveTwistorEinsteinGerms.ActualNineInsertionWitnesses
end
