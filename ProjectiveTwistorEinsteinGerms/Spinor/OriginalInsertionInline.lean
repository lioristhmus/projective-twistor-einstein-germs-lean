module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCInsertionSource
public import ProjectiveTwistorEinsteinGerms.Spinor.InlineABCTransport
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCSpencerMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalInsertionInline

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor
open FixedValenceDiagram FixedValenceAtomicMass DiagramBlockEmbedding
open DiagramInputRelabel InlineOccurrenceOrder InlineCoefficientTransport
open ActualABCAssembly ABCAtomicMass ABCInsertionSource OuterPairRepresentationCore

/-- The inverse input transport, at the same original occurrences.
Only rank equalities and the inverse finite permutation are used. -/
def pullInputs {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S)
    (V : ∀ j, MixedInput ℂ (R j) (S j)) : ∀ i, MixedInput ℂ (P i) (Q i) := fun i =>
  castTensor (by simpa only [Equiv.symm_apply_apply] using (congrFun hP (σ i)).symm)
    (by simpa only [Equiv.symm_apply_apply] using (congrFun hQ (σ i)).symm) (V (σ i))

theorem transport_pull {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S)
    (V : ∀ j, MixedInput ℂ (R j) (S j)) :
    transportInputs σ P Q R S hP hQ (pullInputs σ P Q R S hP hQ V) = V := by
  funext j
  apply joint_diagonal_injective _ _
  simp only [transportInputs, pushInputs, pullInputs, joint_castTensor]
  exact congrArg (fun x : Fin b => jointDiagonal (R x) (S x) (V x)) (σ.apply_symm_apply j)

theorem pull_transport {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S)
    (U : ∀ i, MixedInput ℂ (P i) (Q i)) :
    pullInputs σ P Q R S hP hQ (transportInputs σ P Q R S hP hQ U) = U := by
  funext i
  apply joint_diagonal_injective _ _
  simp only [transportInputs, pushInputs, pullInputs, joint_castTensor]
  exact congrArg (fun x : Fin a => jointDiagonal (P x) (Q x) (U x)) (σ.symm_apply_apply i)

theorem transport_surjective {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ) (R S : Fin b → ℕ)
    (hP : (fun j => P (σ.symm j)) = R) (hQ : (fun j => Q (σ.symm j)) = S) :
    Function.Surjective (transportInputs σ P Q R S hP hQ) := by
  intro V
  exact ⟨pullInputs σ P Q R S hP hQ V, transport_pull σ P Q R S hP hQ V⟩

/-- The SAME three original coefficient components preserve both raw
and original Spencer-scaled mass EXACTLY, with readback on EVERY target
full input. This does not assume a source or mass field for the maps. -/
theorem exists_reindex_same {a b : ℕ} (σ : Fin a ≃ Fin b) (P Q : Fin a → ℕ)
    (R S : Fin b → ℕ) (hP : (fun j => P (σ.symm j)) = R)
    (hQ : (fun j => Q (σ.symm j)) = S) {n m : ℕ} (E : Blocks P Q n m) :
    ∃ T : Blocks R S n m,
      (∀ V, assemble T V = assemble E (pullInputs σ P Q R S hP hQ V)) ∧
      (∀ V, assemble (ABCSpencerMass.scale T) V =
        assemble (ABCSpencerMass.scale E) (pullInputs σ P Q R S hP hQ V)) ∧
      mass T = mass E ∧ mass (ABCSpencerMass.scale T) = mass (ABCSpencerMass.scale E) := by
  obtain ⟨A, hA, mA⟩ := exists_reindex_typed σ P Q R S hP hQ E.1
  obtain ⟨B, hB, mB⟩ := exists_reindex_typed σ P Q R S hP hQ E.2.1
  obtain ⟨C, hC, mC⟩ := exists_reindex_typed σ P Q R S hP hQ E.2.2
  have hA' (V : ∀ j, MixedInput ℂ (R j) (S j)) :
      A.val V = E.1.val (pullInputs σ P Q R S hP hQ V) := by
    have h := hA (pullInputs σ P Q R S hP hQ V)
    rw [transport_pull] at h
    exact h
  have hB' (V : ∀ j, MixedInput ℂ (R j) (S j)) :
      B.val V = E.2.1.val (pullInputs σ P Q R S hP hQ V) := by
    have h := hB (pullInputs σ P Q R S hP hQ V)
    rw [transport_pull] at h
    exact h
  have hC' (V : ∀ j, MixedInput ℂ (R j) (S j)) :
      C.val V = E.2.2.val (pullInputs σ P Q R S hP hQ V) := by
    have h := hC (pullInputs σ P Q R S hP hQ V)
    rw [transport_pull] at h
    exact h
  refine ⟨(A, B, C), ?_, ?_, ?_, ?_⟩
  · intro V
    change restoreA n m (A.val V) + restoreB n m (B.val V) + restoreC n m (C.val V) = _
    rw [hA' V, hB' V, hC' V]
    rfl
  · intro V
    rw [ABCSpencerMass.assemble_scale, ABCSpencerMass.assemble_scale]
    change restoreA n m (_ • A.val V) + restoreB n m (_ • B.val V) +
      restoreC n m (_ • C.val V) = _
    rw [hA' V, hB' V, hC' V]
  · change 2 * atomicMass A + 2 * atomicMass B + atomicMass C = mass E
    rw [mA, mB, mC]
    rfl
  · rw [ABCSpencerMass.mass_scale, ABCSpencerMass.mass_scale]
    change 2 * _ * atomicMass A + 2 * _ * atomicMass B + _ * atomicMass C = _
    rw [mA, mB, mC]

section
variable {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
variable (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ)

/-- Inverse of the ORIGINAL prefix/inner/suffix occurrence permutation.
Repeated record labels retain their distinct occurrence positions. -/
def pullInline (V : ∀ j : Fin (a + b),
    MixedInput ℂ (p (wordAt v outer inner j)) (q (wordAt v outer inner j))) :
    Inputs (fun i => p (outer i)) (fun i => q (outer i)) v
      (fun i => p (inner i)) (fun i => q (inner i)) :=
  pullInputs (equiv v) _ _ _ _ (word_ranks v outer inner p) (word_ranks v outer inner q) V

theorem exists_inline_same (n m : ℕ)
    (E : Blocks (degrees (fun i => p (outer (v.succAbove i))) (fun i => p (inner i)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun i => q (inner i))) n m) :
    ∃ T : Blocks (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j)) n m,
      (∀ V, assemble T V = assemble E (pullInline v outer inner p q V)) ∧
      (∀ V, assemble (ABCSpencerMass.scale T) V =
        assemble (ABCSpencerMass.scale E) (pullInline v outer inner p q V)) ∧
      mass T = mass E ∧ mass (ABCSpencerMass.scale T) = mass (ABCSpencerMass.scale E) :=
  exists_reindex_same (equiv v) _ _ _ _ (word_ranks v outer inner p) (word_ranks v outer inner q) E

variable (n m k l : ℕ) (hp : p (outer v) = k + 1) (hq : q (outer v) = l + 1)
variable (B : Blocks (fun i => p (outer i)) (fun i => q (outer i)) n m)
variable (D : Blocks (fun i => p (inner i)) (fun i => q (inner i)) k l)

/-- Literal original full insertion source, expressed on EVERY input
in the ORIGINAL prefix/inner/suffix word order by the inverse permutation. -/
def inlineSource (V : ∀ j : Fin (a + b),
    MixedInput ℂ (p (wordAt v outer inner j)) (q (wordAt v outer inner j))) (z : Index) :
    BiPoly :=
  insertionSource (fun i => p (outer i)) (fun i => q (outer i)) v
    (fun i => p (inner i)) (fun i => q (inner i)) n m k l hp hq
    (pullInline v outer inner p q V) z B D

/-- Move an already constructed actual full-source witness ONCE into
the original inline word order. Its source holds on EVERY target full
input; both ORIGINAL masses are equal before/after transport. The actual
nine-cell/native constructor is separate, not assumed to be completed by
this transport theorem. -/
theorem source_and_bounds (t : ℕ)
    (E : Blocks (degrees (fun i => p (outer (v.succAbove i))) (fun i => p (inner i)))
      (degrees (fun i => q (outer (v.succAbove i))) (fun i => q (inner i))) (n + 1) (m + 1))
    (hE : ∀ (U : Inputs (fun i => p (outer i)) (fun i => q (outer i)) v
        (fun i => p (inner i)) (fun i => q (inner i))) (z : Index),
      jointDiagonal (n + 2) (m + 2) (assemble E U z) =
        insertionSource (fun i => p (outer i)) (fun i => q (outer i)) v
          (fun i => p (inner i)) (fun i => q (inner i)) n m k l hp hq U z B D)
    (hraw : mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D)
    (hscaled : mass (ABCSpencerMass.scale E) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D) :
    ∃ T : Blocks (fun j => p (wordAt v outer inner j)) (fun j => q (wordAt v outer inner j))
        (n + 1) (m + 1),
      (∀ V z, jointDiagonal (n + 2) (m + 2) (assemble T V z) =
        inlineSource v outer inner p q n m k l hp hq B D V z) ∧
      (∀ V, assemble (ABCSpencerMass.scale T) V =
        assemble (ABCSpencerMass.scale E) (pullInline v outer inner p q V)) ∧
      mass T = mass E ∧ mass (ABCSpencerMass.scale T) = mass (ABCSpencerMass.scale E) ∧
      mass T ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass (ABCSpencerMass.scale T) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  obtain ⟨T, he, hs, hm, hsm⟩ := exists_inline_same v outer inner p q (n + 1) (m + 1) E
  refine ⟨T, ?_, hs, hm, hsm, hm.trans_le hraw, hsm.trans_le hscaled⟩
  intro V z
  rw [he V]
  exact hE (pullInline v outer inner p q V) z

end
end ProjectiveTwistorEinsteinGerms.OriginalInsertionInline
end
