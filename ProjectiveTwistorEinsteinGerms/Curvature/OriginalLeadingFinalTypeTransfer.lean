module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingFinalWordTransfer
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalFinalTypeCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingFinalTypeTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient OriginalFinalTypeCoefficient
open InlineCoefficientTransport OriginalGeneratorCoefficientSplit
open OriginalLeadingPositionInput ActualABCAssembly ABCAtomicMass ActualContractionTensor
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge

def positionSource {a b c : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → Index → MixedInput ℂ (n + 1) (m + 1) := fun cd ab =>
  orderedCoefficient z (n + 1) (m + 1)
    (fun k => positionPart outer inner v (D cd) (P ab k)) V

private theorem positionSource_mismatched_zero {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (h : List.ofFn (fun i => recordType (z i)) ≠
      List.ofFn (fun i => recordType (wordAt v outer inner i)))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    positionSource outer inner v z D n m P V = 0 := by
  funext cd ab
  exact positionPart_mismatched_type_zero outer inner v z (D cd) (n + 1) (m + 1) (P ab) h V


/-- The original M/Jstar/tau image of the SAME positional full coefficient.
This definition changes neither source order nor tensor normalization. -/
def positionImage {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → MixedInput ℂ (n + 2) (m + 2) :=
  MInput (n + 1) (m + 1) (JAdjointInput (n + 1) (m + 1)
    (tau (n + 1) (m + 1) (doubleReadout (n + 1) (m + 1)
      (positionSource outer inner v z D n m P V))))

private theorem actual_image_zero (n m : ℕ) :
    MInput n m (JAdjointInput n m (tau n m (doubleReadout n m
      (0 : Index → Index → MixedInput ℂ n m)))) = 0 := by
  have hd : doubleReadout n m (0 : Index → Index → MixedInput ℂ n m) = 0 := by
    ext x
    change (FullTensorHermitianNorm.fullTensor n m (0 : MixedInput ℂ n m)) x.2.2 = 0
    simp
  have hJ : JAdjointInput n m (0 : EuclideanSpace ℂ (DoubleIndex n m)) = 0 := by
    simpa only [zero_smul] using JAdjoint_smul n m (0 : ℂ)
      (0 : EuclideanSpace ℂ (DoubleIndex n m))
  have hM : MInput n m (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    simpa only [zero_smul] using MInput_smul n m (0 : ℂ)
      (0 : Index → MixedInput ℂ (n + 1) (m + 1))
  rw [hd, map_zero, hJ, hM]

/-- A wrong ordered final type gives the ACTUAL zero Spencer image at
every independent full input, including wrong arity and repeated labels. -/
theorem positionImage_mismatched_zero {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (h : List.ofFn (fun i => recordType (z i)) ≠
      List.ofFn (fun i => recordType (wordAt v outer inner i)))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    positionImage outer inner v z D n m P V = 0 := by
  unfold positionImage
  rw [positionSource_mismatched_zero outer inner v z D n m P h V]
  exact actual_image_zero (n + 1) (m + 1)

/-- Equality-only type transport preserves the actual image on the full
input family. No diagonal/polarization or extra representation premise. -/
theorem positionImage_type_transport {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (w z : Fin d → RecordVariable)
    (h : ∀ i, recordType (w i) = recordType (z i))
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    positionImage outer inner v z D n m P V =
      positionImage outer inner v w D n m P (pullTypeInputs w z h V) := by
  have he : positionSource outer inner v z D n m P V =
      positionSource outer inner v w D n m P (pullTypeInputs w z h V) := by
    funext cd ab
    exact orderedCoefficient_type_transport w z h (n + 1) (m + 1) _ V
  unfold positionImage
  rw [he]

/-- The witness on another presentation of the same ordered types has
EXACTLY the same original weighted infimum mass. -/
theorem exists_type_image_same_mass {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (w z : Fin d → RecordVariable)
    (h : ∀ i, recordType (w i) = recordType (z i))
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (E : Blocks (fun i => leftValence (w i)) (fun i => rightValence (w i)) (n + 1) (m + 1))
    (hE : ∀ V, assemble E V = positionImage outer inner v w D n m P V) :
    ∃ T : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble T V = positionImage outer inner v z D n m P V) ∧ mass T = mass E := by
  obtain ⟨T, hT, _hscale, hm, _hsm⟩ := exists_type_ABC_same w z h E
  refine ⟨T, ?_, hm⟩
  intro V
  exact (hT V).trans ((hE _).trans
    (positionImage_type_transport outer inner v w z h D n m P V).symm)

/-- The actual original leading source on any MATCHED final type word.
Only the explicit prior-rank B evaluation is assumed; the same paper c_r
bound follows from the accepted original linear transfer. -/
theorem exists_matching_leading {a : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (hz : outer v ≠ .inl ()) (z : Fin (a + 1) → RecordVariable)
    (h : ∀ i, recordType (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i) =
      recordType (z i))
    (r n m : ℕ)
    (hshape : (n + 2 = r + 4 ∧ m + 2 = r) ∨ (n + 2 = r ∧ m + 2 = r + 4))
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ T : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble T V = positionImage outer (fun _ : Fin 1 => raiseRecord (outer v))
        v z (fun cd => leadingGenerator cd) n m P V) ∧
      mass T ≤ OrderedLinearBudget.c r * mass B := by
  obtain ⟨E, hE, hm⟩ := OriginalLeadingFinalWordTransfer.exists_native_final_word_transfer
    outer v hz r n m hshape P B hB
  obtain ⟨T, hT, hmass⟩ := exists_type_image_same_mass outer
    (fun _ : Fin 1 => raiseRecord (outer v)) v
    (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v))) z h
    (fun cd => leadingGenerator cd) n m P E hE
  exact ⟨T, hT, hmass.trans_le hm⟩

/-- ALL final type words and arities, with the zero branches included.
One original ABC witness is chosen before quantifying over ALL independent
full inputs; no final-word match or nonzero-source hypothesis is needed. -/
theorem exists_leading_all_types {a d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (hz : outer v ≠ .inl ()) (z : Fin d → RecordVariable) (r n m : ℕ)
    (hshape : (n + 2 = r + 4 ∧ m + 2 = r) ∨ (n + 2 = r ∧ m + 2 = r + 4))
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ T : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble T V = positionImage outer (fun _ : Fin 1 => raiseRecord (outer v))
        v z (fun cd => leadingGenerator cd) n m P V) ∧
      mass T ≤ OrderedLinearBudget.c r * mass B := by
  classical
  by_cases he : List.ofFn (fun i => recordType (z i)) =
      List.ofFn (fun i => recordType
        (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
  · have hd : d = a + 1 := by
      simpa only [List.length_ofFn] using congrArg List.length he
    subst d
    have hf := List.ofFn_injective he
    exact exists_matching_leading outer v hz z (fun i => congrFun hf.symm i)
      r n m hshape P B hB
  · refine ⟨0, ?_, ?_⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (n + 1) (m + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero, positionImage_mismatched_zero outer
        (fun _ : Fin 1 => raiseRecord (outer v)) v z
        (fun cd => leadingGenerator cd) n m P he V]
    · rw [mass_zero]
      exact mul_nonneg (OrderedLinearBudget.c_pos r (by rcases hshape with h | h <;> omega)).le
        (mass_nonneg B)

/-- A ZERO-EXTENDED native budget on all final words. Wrong type/arity
contributions receive budget ZERO before finite positional sums, so no
spurious multiplicity of noncontributing outer types is introduced. -/
theorem exists_leading_with_type_budget {a d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (hz : outer v ≠ .inl ()) (z : Fin d → RecordVariable) (r n m : ℕ)
    (hshape : (n + 2 = r + 4 ∧ m + 2 = r) ∨ (n + 2 = r ∧ m + 2 = r + 4))
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ T : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble T V = positionImage outer (fun _ : Fin 1 => raiseRecord (outer v))
        v z (fun cd => leadingGenerator cd) n m P V) ∧
      mass T ≤ (if List.ofFn (fun i => recordType (z i)) =
        List.ofFn (fun i => recordType (wordAt v outer
          (fun _ : Fin 1 => raiseRecord (outer v)) i)) then OrderedLinearBudget.c r * mass B else 0) := by
  classical
  by_cases he : List.ofFn (fun i => recordType (z i)) =
      List.ofFn (fun i => recordType
        (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
  · obtain ⟨T, hT, hm⟩ := exists_leading_all_types outer v hz z r n m hshape P B hB
    refine ⟨T, hT, ?_⟩
    simpa only [ite_eq_left he] using hm
  · refine ⟨0, ?_, ?_⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (n + 1) (m + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero, positionImage_mismatched_zero outer
        (fun _ : Fin 1 => raiseRecord (outer v)) v z
        (fun cd => leadingGenerator cd) n m P he V]
    · simp only [mass_zero, ite_eq_right he, le_refl]

end ProjectiveTwistorEinsteinGerms.OriginalLeadingFinalTypeTransfer
end
