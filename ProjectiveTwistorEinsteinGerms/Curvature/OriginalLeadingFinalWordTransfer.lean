module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingPositionABCTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingFinalWordTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalLeadingPositionInput OriginalGeneratorCoefficientSplit OriginalLeadingHermitianBound
open ActualContractionTensor AtomicFreeFactorExtension DiagramBlockEmbedding
open OuterPairRepresentationCore InlineCoefficientTransport FixedValenceShiftAtoms
open ActualABCAssembly ABCAtomicMass SameInputTwoSpinSlotTransfer OriginalLinearABCTransfer
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge

open OriginalLeadingPositionABCTransfer

private theorem inline_one_inner {a : ℕ} (v : Fin (a + 1)) :
    InlineOccurrenceOrder.equiv v (Fin.natAdd a (0 : Fin 1)) = v := by
  apply Fin.ext
  rw [InlineOccurrenceOrder.inner_position]
  simp only [Fin.val_zero, Nat.add_zero]

private theorem inline_one_external {a : ℕ} (v : Fin (a + 1)) (j : Fin a) :
    InlineOccurrenceOrder.equiv v (Fin.castAdd 1 j) = v.succAbove j := by
  apply Fin.ext
  rw [InlineOccurrenceOrder.external_position]
  by_cases h : j.val < v.val
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt v j h]
    rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc v j (Nat.le_of_not_gt h)]
    rfl


private theorem wordAt_singleton_update {ι : Type*} {a : ℕ} (v : Fin (a + 1))
    (s : Fin (a + 1) → ι) (z : ι) :
    wordAt v s (fun _ : Fin 1 => z) = Function.update s v z := by
  funext i
  refine Fin.succAboveCases v ?_ (fun j => ?_) i
  · have hi : (InlineOccurrenceOrder.equiv v).symm v = Fin.natAdd a (0 : Fin 1) := by
      have h := congrArg (InlineOccurrenceOrder.equiv v).symm (inline_one_inner v)
      simpa only [Equiv.symm_apply_apply] using h.symm
    simp only [wordAt, hi, Fin.append_right, Function.update_self]
  · have he : (InlineOccurrenceOrder.equiv v).symm (v.succAbove j) = Fin.castAdd 1 j := by
      have h := congrArg (InlineOccurrenceOrder.equiv v).symm (inline_one_external v j)
      simpa only [Equiv.symm_apply_apply] using h.symm
    simp only [wordAt, he, Fin.append_left, Function.update_of_ne (Fin.succAbove_ne v j)]

section
variable {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))

theorem raised_left_ranks (hz : outer v ≠ .inl ()) :
    Function.update (fun i => leftValence (outer i)) v (leftValence (outer v) + 1) =
      fun i => leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i) := by
  rw [wordAt_singleton_update]
  funext i
  refine Fin.succAboveCases v ?_ (fun j => ?_) i
  · simp only [Function.update_self]
    exact (congrArg Prod.fst (raised_valences (outer v) hz)).symm
  · simp only [Function.update_of_ne (Fin.succAbove_ne v j)]

theorem raised_right_ranks (hz : outer v ≠ .inl ()) :
    Function.update (fun i => rightValence (outer i)) v (rightValence (outer v) + 1) =
      fun i => rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i) := by
  rw [wordAt_singleton_update]
  funext i
  refine Fin.succAboveCases v ?_ (fun j => ?_) i
  · simp only [Function.update_self]
    exact (congrArg Prod.snd (raised_valences (outer v) hz)).symm
  · simp only [Function.update_of_ne (Fin.succAbove_ne v j)]

/-- Exact equality with the inverse original input transport on EVERY
independent final-word full tensor family. No restriction to pure tensors. -/
theorem reconstructed_inputs (hz : outer v ≠ .inl ())
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    replaceBothInputs _ _ (oldInputs outer v V) v (higherInput outer v hz V) =
      OriginalInsertionInline.pullInputs (Equiv.refl (Fin (a + 1)))
        (Function.update (fun i => leftValence (outer i)) v (leftValence (outer v) + 1))
        (Function.update (fun i => rightValence (outer i)) v (rightValence (outer v) + 1))
        (fun i => leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
        (fun i => rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
        (raised_left_ranks outer v hz) (raised_right_ranks outer v hz) V := by
  funext i
  apply BiTensorDiagonal.joint_diagonal_injective _ _
  change BiTensorDiagonal.jointDiagonal _ _ (replaceBothInputs _ _ (oldInputs outer v V) v
      (higherInput outer v hz V) i) = BiTensorDiagonal.jointDiagonal _ _
        (castTensor (congrFun (raised_left_ranks outer v hz) i).symm
          (congrFun (raised_right_ranks outer v hz) i).symm (V i))
  rw [joint_castTensor]
  rw [congrFun (joint_replaceBothInputs _ _ (oldInputs outer v V) v (higherInput outer v hz V)) i]
  refine Fin.succAboveCases v ?_ (fun j => ?_) i
  · rw [Function.update_self]
    simp only [higherInput, innerInputs, OriginalInsertionInline.pullInline,
      OriginalInsertionInline.pullInputs, joint_castTensor]
    exact congrArg (fun i => BiTensorDiagonal.jointDiagonal _ _ (V i)) (inline_one_inner v)
  · rw [Function.update_of_ne (Fin.succAbove_ne v j)]
    simp only [oldInputs, insert_joint_other, externalInputs, OriginalInsertionInline.pullInline,
      OriginalInsertionInline.pullInputs, joint_castTensor]
    exact congrArg (fun i => BiTensorDiagonal.jointDiagonal _ _ (V i)) (inline_one_external v j)

/-- The SAME ABC coefficients in the EXACT final original word types,
with equality of the original weighted infimum mass, not a new upper mass. -/
theorem exists_final_word_same_mass (hz : outer v ≠ .inl ()) (n m : ℕ)
    (E : Blocks
      (Function.update (fun i => leftValence (outer i)) v (leftValence (outer v) + 1))
      (Function.update (fun i => rightValence (outer i)) v (rightValence (outer v) + 1)) n m) :
    ∃ F : Blocks
      (fun i => leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (fun i => rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i)) n m,
      (∀ V, assemble F V = assemble E
        (replaceBothInputs _ _ (oldInputs outer v V) v (higherInput outer v hz V))) ∧
      mass F = mass E := by
  obtain ⟨F, hF, _hs, hm, _hsm⟩ := OriginalInsertionInline.exists_reindex_same
    (Equiv.refl (Fin (a + 1))) _ _ _ _
    (raised_left_ranks outer v hz) (raised_right_ranks outer v hz) E
  refine ⟨F, ?_, hm⟩
  intro V
  rw [hF, reconstructed_inputs outer v hz V]

/-- Actual M/Jstar/tau of the ORIGINAL position LIST source now has
an ABC coefficient on its original final-word input family, with the exact
linear component matrix and the same original coefficient mass. -/
theorem exists_final_word_transfer (hz : outer v ≠ .inl ()) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ F : Blocks
      (fun i => leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (fun i => rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (n + 1) (m + 1),
      (∀ V, assemble F V = MInput (n + 1) (m + 1) (JAdjointInput (n + 1) (m + 1)
        (tau (n + 1) (m + 1) (doubleReadout (n + 1) (m + 1)
          (leadingPositionSource outer v n m P V))))) ∧
      mass F ≤ OrderedLinearBudget.transferredMass
        (n + 2) (m + 2) (FixedValenceAtomicMass.atomicMass B.1)
        (FixedValenceAtomicMass.atomicMass B.2.1) (FixedValenceAtomicMass.atomicMass B.2.2) := by
  obtain ⟨E, hE, hm⟩ := exists_leading_position_transfer outer v hz n m P B hB
  obtain ⟨F, hF, hmF⟩ := exists_final_word_same_mass outer v hz (n + 1) (m + 1) E
  refine ⟨F, ?_, hmF.trans_le hm⟩
  intro V
  exact (hF V).trans (hE V)

/-- BOTH native physical chiralities have the paper's c_r bound on
the EXACT original final-word coefficient; no additional mass premise. -/
theorem exists_native_final_word_transfer (hz : outer v ≠ .inl ()) (r n m : ℕ)
    (hshape : (n + 2 = r + 4 ∧ m + 2 = r) ∨ (n + 2 = r ∧ m + 2 = r + 4))
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ F : Blocks
      (fun i => leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (fun i => rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (n + 1) (m + 1),
      (∀ V, assemble F V = MInput (n + 1) (m + 1) (JAdjointInput (n + 1) (m + 1)
        (tau (n + 1) (m + 1) (doubleReadout (n + 1) (m + 1)
          (leadingPositionSource outer v n m P V))))) ∧
      mass F ≤ OrderedLinearBudget.c r * mass B := by
  obtain ⟨F, hF, hm⟩ := exists_final_word_transfer outer v hz n m P B hB
  refine ⟨F, hF, hm.trans ?_⟩
  rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hL : (n : ℝ) + 2 = (r : ℝ) + 4 := by exact_mod_cast hl
    have hR : (m : ℝ) + 2 = (r : ℝ) := by exact_mod_cast hr
    rw [hL, hR]
    exact OrderedLinearBudget.positive_chirality_transfer r (by omega) _ _ _
      (FixedValenceAtomicMass.atomicMass_nonneg B.1)
      (FixedValenceAtomicMass.atomicMass_nonneg B.2.1)
  · have hL : (n : ℝ) + 2 = (r : ℝ) := by exact_mod_cast hl
    have hR : (m : ℝ) + 2 = (r : ℝ) + 4 := by exact_mod_cast hr
    rw [hL, hR]
    exact OrderedLinearBudget.negative_chirality_transfer r (by omega) _ _ _
      (FixedValenceAtomicMass.atomicMass_nonneg B.1)
      (FixedValenceAtomicMass.atomicMass_nonneg B.2.1)

end
end ProjectiveTwistorEinsteinGerms.OriginalLeadingFinalWordTransfer
end
