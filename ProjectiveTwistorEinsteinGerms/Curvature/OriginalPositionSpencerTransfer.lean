module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalFinalTypeCoefficient
public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalTypedInsertionTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPositionSpencerTransfer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalFinalTypeCoefficient AtomicFreeFactorExtension ActualContractionTensor
open DiagramBlockEmbedding OuterPairRepresentationCore InlineCoefficientTransport
open ActualABCAssembly ABCAtomicMass NativeABCInsertionBound OriginalTypedInsertionTransfer
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/-- The actual native positional LIST coefficient, with both original
source directions and all independent final-word inputs retained. -/
def positionSource {a b c : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → Index → MixedInput ℂ (n + 1) (m + 1) := fun cd ab =>
  orderedCoefficient z (n + 1) (m + 1)
    (fun k => positionPart outer inner v (D cd) (P ab k)) V

theorem positionSource_mismatched_zero {a b c : ℕ}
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

private theorem insertFamily_cast {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (k l : ℕ) (hp : p v = k) (hq : q v = l)
    (U : MixedInput ℂ k l)
    (V : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) :
    insertFamily p q v (p v) (q v) rfl rfl (castTensor hp.symm hq.symm U) V =
      insertFamily p q v k l hp hq U V := by
  cases hp
  cases hq
  rfl

/-- Exact bridge from the native positional LIST to original coefficient-one
insertion. The two evaluation hypotheses are the explicit prior-coefficient
induction hypotheses; no representation is added to the original recursion. -/
theorem positionSource_actual {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + b) → RecordVariable)
    (h : ∀ i, recordType (wordAt v outer inner i) = recordType (z i))
    (D : Index → RecordVariable → Expansion RecordVariable) (n m k l : ℕ)
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (hp : leftValence (outer v) = k + 1) (hq : rightValence (outer v) = l + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i)) k l)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => D cd (componentVariable (outer v) s)) W =
        castTensor hp.symm hq.symm (assemble C W cd))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    positionSource outer inner v z D n m P V =
      inlineInsertion v outer inner leftValence rightValence n m k l hp hq B C
        (pullTypeInputs (wordAt v outer inner) z h V) := by
  funext cd ab
  have he := positionPart_matching_actual outer inner v z h (D cd) (n + 1) (m + 1) (P ab) V
  dsimp only at he
  rw [hC, hB] at he
  let W := pullTypeInputs (wordAt v outer inner) z h V
  let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence W
  have hi := insertFamily_cast (fun i => leftValence (outer i))
    (fun i => rightValence (outer i)) v (k + 1) (l + 1) hp hq
    (assemble C (innerInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U) cd)
    (externalInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U)
  exact he.trans (congrArg (fun X => assemble B X ab) hi)

/-- The actual original positional LIST coefficient has an ABC output
representing its ACTUAL M Jstar tau image, with the native inverse-order
gain, on EVERY full input of the matched original final type word.
The prior ABC evaluations are structural-induction premises, not a claim
that the full original Q membership induction has already been completed. -/
theorem exists_native_position_transfer {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + b) → RecordVariable)
    (h : ∀ i, recordType (wordAt v outer inner i) = recordType (z i))
    (D : Index → RecordVariable → Expansion RecordVariable)
    (r t : ℕ) (outerNegative innerNegative : Bool)
    (P : Index → (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → Expansion RecordVariable)
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1) (P ab) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => D cd (componentVariable (outer v) s)) W =
        castTensor hp.symm hq.symm (assemble C W cd))
    (hvalence : (∑ i : Fin (a + 1), leftValence (outer i)) +
        (∑ i : Fin (a + 1), rightValence (outer i)) ≤
      outerLeft r outerNegative + outerRight r outerNegative + 4)
    (ht : 0 < t) (htr : t ≤ r - 2) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V =
        MInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
          (JAdjointInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
            (tau (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
              (doubleReadout (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
                (positionSource outer inner v z D
                  (outerLeft r outerNegative) (outerRight r outerNegative) P V))))) ∧
      mass E ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  obtain ⟨T, he, hm, hpaper⟩ := exists_actual_transfer v outer inner leftValence rightValence
    r t outerNegative innerNegative hp hq B C hvalence ht htr
  obtain ⟨E, hE, _hscaled, hmass, _hscaledMass⟩ :=
    exists_type_ABC_same (wordAt v outer inner) z h T
  refine ⟨E, ?_, hmass.trans_le hm, hmass.trans_le hpaper⟩
  intro V
  rw [hE V, he]
  rw [positionSource_actual outer inner v z h D
    (outerLeft r outerNegative) (outerRight r outerNegative)
    (innerLeft t innerNegative) (innerRight t innerNegative) P hp hq B C hB hC V]

end ProjectiveTwistorEinsteinGerms.OriginalPositionSpencerTransfer
end
