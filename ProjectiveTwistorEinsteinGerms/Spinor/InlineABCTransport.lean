module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass
public import ProjectiveTwistorEinsteinGerms.Spinor.InlineCoefficientTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.InlineABCTransport

open FixedTangent Spinor FixedValenceAtomicMass DiagramBlockEmbedding InlineOccurrenceOrder
open InlineCoefficientTransport ActualABCAssembly

/-- Transport the entire ORIGINAL ABC triple by a proved input reindexing.
All three coefficient spans, actual restored tensor and the same weighted
infimum mass are preserved together; no equivalence or mass field is assumed. -/
theorem exists_reindex {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S) {n m : ℕ}
    (B : ABCAtomicMass.Blocks P Q n m) :
    ∃ T : ABCAtomicMass.Blocks R S n m,
      (∀ U, ABCAtomicMass.assemble T (transportInputs σ P Q R S hP hQ U) =
        ABCAtomicMass.assemble B U) ∧ ABCAtomicMass.mass T = ABCAtomicMass.mass B := by
  obtain ⟨A, hA, mA⟩ := exists_reindex_typed σ P Q R S hP hQ B.1
  obtain ⟨D, hD, mD⟩ := exists_reindex_typed σ P Q R S hP hQ B.2.1
  obtain ⟨C, hC, mC⟩ := exists_reindex_typed σ P Q R S hP hQ B.2.2
  refine ⟨(A, D, C), ?_, ?_⟩
  · intro U
    change restoreA n m (A.val (transportInputs σ P Q R S hP hQ U)) +
      restoreB n m (D.val (transportInputs σ P Q R S hP hQ U)) +
      restoreC n m (C.val (transportInputs σ P Q R S hP hQ U)) = _
    rw [hA U, hD U, hC U]
    rfl
  · change 2 * atomicMass A + 2 * atomicMass D + atomicMass C = ABCAtomicMass.mass B
    rw [mA, mD, mC]
    rfl

/-- The SAME actual weighted ABC coefficient in the literal original
prefix/inner/suffix order, at the original specified occurrence. -/
theorem coefficient_exists {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ) (n m : ℕ)
    (B : ABCAtomicMass.Blocks
      (degrees (fun i => p (outer (v.succAbove i))) (fun k => p (inner k)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun k => q (inner k))) n m) :
    ∃ T : ABCAtomicMass.Blocks (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j)) n m,
      (∀ U, ABCAtomicMass.assemble T (transportInputs (equiv v) _ _ _ _
        (word_ranks v outer inner p) (word_ranks v outer inner q) U) = ABCAtomicMass.assemble B U) ∧
      ABCAtomicMass.mass T = ABCAtomicMass.mass B :=
  exists_reindex (equiv v) _ _ _ _ (word_ranks v outer inner p) (word_ranks v outer inner q) B

theorem bound_preserved {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ) (n m : ℕ)
    (B : ABCAtomicMass.Blocks
      (degrees (fun i => p (outer (v.succAbove i))) (fun k => p (inner k)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun k => q (inner k))) n m)
    (K : ℝ) (hB : ABCAtomicMass.mass B ≤ K) :
    ∃ T : ABCAtomicMass.Blocks (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j)) n m,
      (∀ U, ABCAtomicMass.assemble T (transportInputs (equiv v) _ _ _ _
        (word_ranks v outer inner p) (word_ranks v outer inner q) U) = ABCAtomicMass.assemble B U) ∧
      ABCAtomicMass.mass T = ABCAtomicMass.mass B ∧ ABCAtomicMass.mass T ≤ K := by
  obtain ⟨T, he, hm⟩ := coefficient_exists v outer inner p q n m B
  exact ⟨T, he, hm, hm.trans_le hB⟩

end ProjectiveTwistorEinsteinGerms.InlineABCTransport
end
