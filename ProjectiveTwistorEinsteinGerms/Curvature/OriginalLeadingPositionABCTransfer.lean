module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalLinearABCTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingPositionABCTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalLeadingPositionInput OriginalGeneratorCoefficientSplit OriginalLeadingHermitianBound
open ActualContractionTensor AtomicFreeFactorExtension DiagramBlockEmbedding
open OuterPairRepresentationCore InlineCoefficientTransport FixedValenceShiftAtoms
open ActualABCAssembly ABCAtomicMass SameInputTwoSpinSlotTransfer OriginalLinearABCTransfer
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge

theorem raised_valences (z : RecordVariable) (hz : z ≠ .inl ()) :
    (leftValence (raiseRecord z), rightValence (raiseRecord z)) =
      (leftValence z + 1, rightValence z + 1) := by
  rcases z with u | ⟨r, q⟩
  · cases u
    exact (hz rfl).elim
  · exact raiseRecord_valences r q

/-- The original leading map on a full raised record is exactly the
same physical two-slot insertion, including the negative component swap. -/
theorem leadingInput_basis (cd : Index) (z : RecordVariable) (hz : z ≠ .inl ())
    (W : MixedInput ℂ (leftValence (raiseRecord z)) (rightValence (raiseRecord z))) :
    leadingInput cd z W = basisInsertion cd (leftValence z) (rightValence z)
      (castTensor (congrArg Prod.fst (raised_valences z hz))
        (congrArg Prod.snd (raised_valences z hz)) W) := by
  rcases z with u | ⟨r, c, k⟩
  · cases u
    exact (hz rfl).elim
  · fin_cases c <;> rfl

private theorem insertFamily_update {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (X : MixedInput ℂ (p v) (q v))
    (W : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) :
    insertFamily p q v (p v) (q v) rfl rfl X W =
      Function.update (insertFamily p q v (p v) (q v) rfl rfl 0 W) v X := by
  funext i
  refine Fin.succAboveCases v ?_ (fun j => ?_) i
  · simp only [insertFamily, Fin.insertNth_apply_same, Function.update_self]
    rfl
  · rw [Function.update_of_ne (Fin.succAbove_ne v j), insert_joint_other, insert_joint_other]

section
variable {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))

/-- The ENTIRE original fixed-position leading LIST coefficient. -/
def leadingPositionSource (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    Index → Index → MixedInput ℂ (n + 1) (m + 1) := fun cd ab =>
  orderedCoefficient (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)))
    (n + 1) (m + 1) (fun k =>
      positionPart outer (fun _ : Fin 1 => raiseRecord (outer v)) v
        (leadingGenerator cd) (P ab k)) V

/-- Explicit input reconstruction for the accepted linear ABC map.
The zero at the selected old slot is always overwritten before use. -/
def oldInputs
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    ∀ i, MixedInput ℂ (leftValence (outer i)) (rightValence (outer i)) :=
  let inner : Fin 1 → RecordVariable := fun _ => raiseRecord (outer v)
  let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
  insertFamily (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) v
    (leftValence (outer v)) (rightValence (outer v)) rfl rfl 0
    (externalInputs _ _ (fun i => leftValence (inner i)) (fun i => rightValence (inner i)) U)

def higherInput (hz : outer v ≠ .inl ())
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    MixedInput ℂ (leftValence (outer v) + 1) (rightValence (outer v) + 1) :=
  let inner : Fin 1 → RecordVariable := fun _ => raiseRecord (outer v)
  let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
  castTensor (congrArg Prod.fst (raised_valences (outer v) hz))
    (congrArg Prod.snd (raised_valences (outer v) hz))
    (innerInputs _ _ (fun i => leftValence (inner i)) (fun i => rightValence (inner i)) U 0)

/-- Exact source identity on EVERY independent final inline tensor input.
The sole ABC evaluation premise is the explicit prior-coefficient IH. -/
theorem leadingPositionSource_actual (hz : outer v ≠ .inl ()) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab)
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    leadingPositionSource outer v n m P V = fun cd =>
      assemble B (Function.update (oldInputs outer v V) v
        (basisInsertion cd (leftValence (outer v)) (rightValence (outer v))
          (higherInput outer v hz V))) := by
  funext cd ab
  have h := positionPart_leading_actual outer v cd (n + 1) (m + 1) (P ab) V
  dsimp only at h
  rw [hB, leadingInput_basis cd (outer v) hz, insertFamily_update] at h
  exact h

/-- The fixed accepted ABC transfer now represents the ACTUAL original
leading LIST source. No source or mass witness is added to the recursion.
The output input family is displayed explicitly through original pullInline. -/
theorem exists_leading_position_transfer (hz : outer v ≠ .inl ()) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ E : Blocks
      (Function.update (fun i => leftValence (outer i)) v (leftValence (outer v) + 1))
      (Function.update (fun i => rightValence (outer i)) v (rightValence (outer v) + 1))
      (n + 1) (m + 1),
      (∀ V, assemble E (replaceBothInputs _ _ (oldInputs outer v V) v (higherInput outer v hz V)) =
        MInput (n + 1) (m + 1) (JAdjointInput (n + 1) (m + 1)
          (tau (n + 1) (m + 1) (doubleReadout (n + 1) (m + 1)
            (leadingPositionSource outer v n m P V))))) ∧
      mass E ≤ OrderedLinearBudget.transferredMass
        (n + 2) (m + 2) (FixedValenceAtomicMass.atomicMass B.1)
        (FixedValenceAtomicMass.atomicMass B.2.1) (FixedValenceAtomicMass.atomicMass B.2.2) := by
  obtain ⟨E, hE, hm⟩ := exists_actual_linear_transfer v B
  refine ⟨E, ?_, hm⟩
  intro V
  rw [hE, leadingPositionSource_actual outer v hz n m P B hB V]
  rfl

end
end ProjectiveTwistorEinsteinGerms.OriginalLeadingPositionABCTransfer
end
