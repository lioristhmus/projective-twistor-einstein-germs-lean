module

public import ProjectiveTwistorEinsteinGerms.Spinor.InlineWordIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.InlineCoefficientTransport

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor FixedValenceDiagram FixedValenceAtomicMass
open DiagramInputRelabel DiagramBlockEmbedding InlineOccurrenceOrder

/-- Only proved degree equalities are used to transport the same actual
mixed input; its components and normalization are unchanged. -/
def transportInputs {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S)
    (U : ∀ i, MixedInput ℂ (P i) (Q i)) : ∀ j, MixedInput ℂ (R j) (S j) := fun j =>
  castTensor (congrFun hP j) (congrFun hQ j) (pushInputs σ P Q U j)

theorem exists_reindex_typed {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S) {n m : ℕ}
    (B : diagramSpan P Q n m) :
    ∃ T : diagramSpan R S n m,
      (∀ U, T.val (transportInputs σ P Q R S hP hQ U) = B.val U) ∧ atomicMass T = atomicMass B := by
  cases hP
  cases hQ
  obtain ⟨T, he, hm⟩ := InputRelabelAtomicMass.exists_reindex σ B
  refine ⟨T, ?_, hm⟩
  intro U
  have hi : transportInputs σ P Q (fun j => P (σ.symm j)) (fun j => Q (σ.symm j)) rfl rfl U =
      pushInputs σ P Q U := by
    funext j
    apply joint_diagonal_injective (P (σ.symm j)) (Q (σ.symm j))
    change jointDiagonal _ _ (castTensor _ _ (pushInputs σ P Q U j)) = _
    rw [joint_castTensor]
  rw [hi]
  exact he U

theorem append_map {ι κ : Type*} {a b : ℕ} (s : Fin a → ι) (w : Fin b → ι) (f : ι → κ) :
    Fin.append (fun i => f (s i)) (fun i => f (w i)) = (fun j => f (Fin.append s w j)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-- Actual original word occurrences after substitution, indexed in
their INLINE order. Equal record labels do not merge their occurrence indices. -/
def wordAt {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) : Fin (a + b) → ι :=
  fun j => Fin.append (fun i => outer (v.succAbove i)) inner ((equiv v).symm j)

theorem wordAt_list {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) :
    List.ofFn (wordAt v outer inner) =
      (List.ofFn outer).take v.val ++ List.ofFn inner ++ (List.ofFn outer).drop (v.val + 1) :=
  InlineWordIdentity.splice_original v outer inner

theorem word_ranks {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p : ι → ℕ) :
    (fun j => degrees (fun i => p (outer (v.succAbove i))) (fun k => p (inner k)) ((equiv v).symm j)) =
      (fun j => p (wordAt v outer inner j)) := by
  funext j
  exact congrFun (append_map (fun i => outer (v.succAbove i)) inner p) ((equiv v).symm j)

/-- Exact original coefficient on the inline original WORD: output
existence, actual all-input evaluation and original mass equality are derived. -/
theorem coefficient_exists {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ) (n m : ℕ)
    (B : diagramSpan (degrees (fun i => p (outer (v.succAbove i))) (fun k => p (inner k)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun k => q (inner k))) n m) :
    ∃ T : diagramSpan (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j)) n m,
      (∀ U, T.val (transportInputs (equiv v) _ _ _ _
        (word_ranks v outer inner p) (word_ranks v outer inner q) U) = B.val U) ∧
      atomicMass T = atomicMass B :=
  exists_reindex_typed (equiv v) _ _ _ _ (word_ranks v outer inner p) (word_ranks v outer inner q) B

/-- Every established original local bound (including the inverse-order
gain) transfers to inline word order with scalar ONE. -/
theorem bound_preserved {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ) (n m : ℕ)
    (B : diagramSpan (degrees (fun i => p (outer (v.succAbove i))) (fun k => p (inner k)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun k => q (inner k))) n m)
    (K : ℝ) (hB : atomicMass B ≤ K) :
    ∃ T : diagramSpan (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j)) n m,
      (∀ U, T.val (transportInputs (equiv v) _ _ _ _
        (word_ranks v outer inner p) (word_ranks v outer inner q) U) = B.val U) ∧
      atomicMass T = atomicMass B ∧ atomicMass T ≤ K := by
  obtain ⟨T, he, hm⟩ := coefficient_exists v outer inner p q n m B
  exact ⟨T, he, hm, hm.trans_le hB⟩

end ProjectiveTwistorEinsteinGerms.InlineCoefficientTransport
end
