module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpecifiedRawLowerInputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRawLowerComposition

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal BiOpeningAlgebra BiSpinSwap DiagramBlockEmbedding AtomicFreeFactorExtension
open ActualFirstOpening ActualPrimedReplacement OuterPairRepresentationCore SpecifiedRawLowerInputs
open scoped BigOperators

/-- Actual D_c: evaluate the ORIGINAL outer coefficient on the actual
inner coefficient with the ORIGINAL raw lower inclusion at position v. -/
def leftTensorFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) (c : SpinIndex) : MixedInput ℂ L R :=
  B (insertFamily P Q v (k + 1) (Q v) hp rfl
    (TensorLowerNorm.lower k (Q v) (C (innerInputs _ _ p q U)) c)
    (leftExternal P Q v k p q U))

def rightTensorFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) (c : SpinIndex) : MixedInput ℂ L R :=
  B (insertFamily P Q v (P v) (k + 1) rfl hq
    (TensorRightLowerNorm.rightLower (P v) k (C (innerInputs _ _ p q U)) c)
    (rightExternal P Q v k p q U))

def leftFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) (c : SpinIndex) : BiPoly :=
  jointDiagonal L R (leftTensorFamily P Q v p q k L R hp B C U c)

def rightFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) (c : SpinIndex) : BiPoly :=
  jointDiagonal L R (rightTensorFamily P Q v p q k L R hq B C U c)

/-- Actual E=u^c D_c, with coefficient ONE output contraction. -/
def leftSource {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q k (Q v))
    (U : Inputs (Function.update P v k) Q v p q) : BiPoly :=
  contractLeft (leftFamily P Q v p q k L R hp B C U)

def rightSource {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q (P v) k)
    (U : Inputs P (Function.update Q v k) v p q) : BiPoly :=
  contractRight (rightFamily P Q v p q k L R hq B C U)

theorem left_opening_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q k (Q v))
    (O : CoefficientMap (Function.update P v k) Q (L + 1) R)
    (hO : ∀ uw, AtomicOpeningMass.leftObservation P Q L R v k uw O =
      AtomicOpeningMass.leftSource P Q L R v k hp uw B)
    (U : Inputs (Function.update P v k) Q v p q) :
    jointDiagonal (L + 1) R (O
      (insertFamily (Function.update P v k) Q v k (Q v) (Function.update_self v k P) rfl
        (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      leftSource P Q v p q k L R hp B C U := by
  let W := C (innerInputs _ _ p q U)
  have he := hO (baseFamily P Q v (leftExternal P Q v k p q U), W)
  change jointDiagonal (L + 1) R (O (replaceInputFamily P Q
    (baseFamily P Q v (leftExternal P Q v k p q U)) v k W)) =
      contractLeft (fun c => jointDiagonal L R (B (lowerReplacement P Q
        (baseFamily P Q v (leftExternal P Q v k p q U)) v k hp W c))) at he
  rw [left_replace_insert] at he
  refine he.trans ?_
  apply congrArg contractLeft
  funext c
  rw [lower_left_insert]
  rfl

theorem right_opening_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q (P v) k)
    (O : CoefficientMap P (Function.update Q v k) L (R + 1))
    (hO : ∀ uw, AtomicOpeningMass.rightObservation P Q L R v k uw O =
      AtomicOpeningMass.rightSource P Q L R v k hq uw B)
    (U : Inputs P (Function.update Q v k) v p q) :
    jointDiagonal L (R + 1) (O
      (insertFamily P (Function.update Q v k) v (P v) k rfl (Function.update_self v k Q)
        (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      rightSource P Q v p q k L R hq B C U := by
  let W := C (innerInputs _ _ p q U)
  have he := hO (baseFamily P Q v (rightExternal P Q v k p q U), W)
  change jointDiagonal L (R + 1) (O (replaceInputFamilyRight P Q
    (baseFamily P Q v (rightExternal P Q v k p q U)) v k W)) =
      contractRight (fun c => jointDiagonal L R (B (lowerReplacementRight P Q
        (baseFamily P Q v (rightExternal P Q v k p q U)) v k hq W c))) at he
  rw [right_replace_insert] at he
  refine he.trans ?_
  apply congrArg contractRight
  funext c
  rw [lower_right_insert]
  rfl

/-- Derived actual coefficient representing E directly, with the SAME
original atomic masses and the inverse-order gain; no intermediate source
or desired mass premise remains in the conclusion. -/
theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2)
    (B : diagramSpan P Q L R) (C : diagramSpan p q k (Q v)) :
    ∃ T : diagramSpan (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (L + 1) R,
      (∀ U : Inputs (Function.update P v k) Q v p q,
        AtomicCrossEdgeMass.observation _ _ p q (L + 1) R U T.val =
          leftSource P Q v p q k L R hp B.val C.val U) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨O, hO, T, hT, hb⟩ := OpenedOneEdgeSubstitution.left_exists P Q v p q k L R hp hbudget B C
  refine ⟨T, ?_, hb⟩
  intro U
  exact (hT U).trans (left_opening_observation P Q v p q k L R hp B.val C.val O.val hO U)

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2)
    (B : diagramSpan P Q L R) (C : diagramSpan p q (P v) k) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) L (R + 1),
      (∀ U : Inputs P (Function.update Q v k) v p q,
        AtomicCrossEdgeMass.observation _ _ p q L (R + 1) U T.val =
          rightSource P Q v p q k L R hq B.val C.val U) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨O, hO, T, hT, hb⟩ := OpenedOneEdgeSubstitution.right_exists P Q v p q k L R hq hbudget B C
  refine ⟨T, ?_, hb⟩
  intro U
  exact (hT U).trans (right_opening_observation P Q v p q k L R hq B.val C.val O.val hO U)

end ProjectiveTwistorEinsteinGerms.ActualRawLowerComposition
end
