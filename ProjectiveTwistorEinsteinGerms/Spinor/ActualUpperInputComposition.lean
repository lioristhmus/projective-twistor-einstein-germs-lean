module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOutputProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualUpperInputComposition

open FixedTangent Spinor BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open FixedValenceDiagram ActualFirstOpening ActualPrimedReplacement ActualUpperShift
open ActualChosenFactorTransfer DiagramBlockEmbedding AtomicFreeFactorExtension
open OuterPairRepresentationCore SpecifiedRawLowerInputs

/-- Original normalized upper of the actual inner coefficient at ONE
specified input; all other original full mixed tensors are retained. -/
def leftTensorFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (L R : ℕ) (B : CoefficientMap P Q L R)
    (C : CoefficientMap p q (P v + 1) (Q v))
    (U : Inputs (Function.update P v (P v + 1)) Q v p q) (c : SpinIndex) : MixedInput ℂ L R :=
  B (upperReplacementLeft P Q (baseFamily P Q v (leftExternal P Q v (P v + 1) p q U)) v
    (C (innerInputs _ _ p q U)) c)

def rightTensorFamily {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (L R : ℕ) (B : CoefficientMap P Q L R)
    (C : CoefficientMap p q (P v) (Q v + 1))
    (U : Inputs P (Function.update Q v (Q v + 1)) v p q) (d : SpinIndex) : MixedInput ℂ L R :=
  B (upperReplacementRight P Q (baseFamily P Q v (rightExternal P Q v (Q v + 1) p q U)) v
    (C (innerInputs _ _ p q U)) d)

theorem left_shift_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (B : CoefficientMap P Q (n + 1) m)
    (C : CoefficientMap p q (P v + 1) (Q v))
    (T : CoefficientMap (Function.update P v (P v + 1)) Q (n + 2) m)
    (hT : ∀ uw, AtomicShiftObservation.leftObservation P Q (n + 2) m v uw T =
      AtomicShiftObservation.leftShiftObserved P Q (n + 1) m v uw B)
    (U : Inputs (Function.update P v (P v + 1)) Q v p q) :
    jointDiagonal (n + 2) m (T (insertFamily (Function.update P v (P v + 1)) Q v (P v + 1) (Q v)
      (Function.update_self v (P v + 1) P) rfl (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      contractLeft (fun c => jointDiagonal (n + 1) m (leftTensorFamily P Q v p q (n + 1) m B C U c)) := by
  let W := C (innerInputs _ _ p q U)
  have he := hT (baseFamily P Q v (leftExternal P Q v (P v + 1) p q U), W)
  change jointDiagonal (n + 2) m (T (replaceInputFamily P Q
    (baseFamily P Q v (leftExternal P Q v (P v + 1) p q U)) v (P v + 1) W)) =
      contractLeft (fun c => jointDiagonal (n + 1) m (B (upperReplacementLeft P Q
        (baseFamily P Q v (leftExternal P Q v (P v + 1) p q U)) v W c))) at he
  rw [left_replace_insert] at he
  exact he

theorem right_shift_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (B : CoefficientMap P Q n (m + 1))
    (C : CoefficientMap p q (P v) (Q v + 1))
    (T : CoefficientMap P (Function.update Q v (Q v + 1)) n (m + 2))
    (hT : ∀ uw, AtomicShiftObservation.rightObservation P Q n (m + 2) v uw T =
      AtomicShiftObservation.rightShiftObserved P Q n (m + 1) v uw B)
    (U : Inputs P (Function.update Q v (Q v + 1)) v p q) :
    jointDiagonal n (m + 2) (T (insertFamily P (Function.update Q v (Q v + 1)) v (P v) (Q v + 1)
      rfl (Function.update_self v (Q v + 1) Q) (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      contractRight (fun d => jointDiagonal n (m + 1) (rightTensorFamily P Q v p q n (m + 1) B C U d)) := by
  let W := C (innerInputs _ _ p q U)
  have he := hT (baseFamily P Q v (rightExternal P Q v (Q v + 1) p q U), W)
  change jointDiagonal n (m + 2) (T (replaceInputFamilyRight P Q
    (baseFamily P Q v (rightExternal P Q v (Q v + 1) p q U)) v (Q v + 1) W)) =
      contractRight (fun d => jointDiagonal n (m + 1) (B (upperReplacementRight P Q
        (baseFamily P Q v (rightExternal P Q v (Q v + 1) p q U)) v W d))) at he
  rw [right_replace_insert] at he
  exact he

theorem left_leak_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (B : CoefficientMap P Q (n + 1) m)
    (C : CoefficientMap p q (P v + 1) (Q v))
    (T : CoefficientMap (Function.update P v (P v + 1)) Q n m)
    (hT : ∀ uw, AtomicShiftObservation.leftObservation P Q n m v uw T =
      AtomicShiftObservation.leftLeakObserved P Q (n + 1) m v uw B)
    (U : Inputs (Function.update P v (P v + 1)) Q v p q) :
    jointDiagonal n m (T (insertFamily (Function.update P v (P v + 1)) Q v (P v + 1) (Q v)
      (Function.update_self v (P v + 1) P) rfl (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m
        (transferTensorLeft n m (leftTensorFamily P Q v p q (n + 1) m B C U) c)) := by
  let V := baseFamily P Q v (leftExternal P Q v (P v + 1) p q U)
  let W := C (innerInputs _ _ p q U)
  have he := hT (V, W)
  change jointDiagonal n m (T (replaceInputFamily P Q V v (P v + 1) W)) =
    AtomicShiftObservation.leftLeakObserved P Q (n + 1) m v (V, W) B at he
  dsimp only [V] at he
  rw [left_replace_insert] at he
  refine he.trans ?_
  rw [AtomicShiftObservation.leftLeakObserved_eq P Q (n + 1) m v (V, W) B (by omega)]
  apply congrArg (stripLeft (n + 1))
  funext c
  exact (transferTensorLeft_joint n m (leftTensorFamily P Q v p q (n + 1) m B C U) c).symm

theorem right_leak_observation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (B : CoefficientMap P Q n (m + 1))
    (C : CoefficientMap p q (P v) (Q v + 1))
    (T : CoefficientMap P (Function.update Q v (Q v + 1)) n m)
    (hT : ∀ uw, AtomicShiftObservation.rightObservation P Q n m v uw T =
      AtomicShiftObservation.rightLeakObserved P Q n (m + 1) v uw B)
    (U : Inputs P (Function.update Q v (Q v + 1)) v p q) :
    jointDiagonal n m (T (insertFamily P (Function.update Q v (Q v + 1)) v (P v) (Q v + 1)
      rfl (Function.update_self v (Q v + 1) Q) (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) =
      stripRight (m + 1) (fun d => jointDiagonal n (m + 1)
        (transferTensorRight n m (rightTensorFamily P Q v p q n (m + 1) B C U) d)) := by
  let V := baseFamily P Q v (rightExternal P Q v (Q v + 1) p q U)
  let W := C (innerInputs _ _ p q U)
  have he := hT (V, W)
  change jointDiagonal n m (T (replaceInputFamilyRight P Q V v (Q v + 1) W)) =
    AtomicShiftObservation.rightLeakObserved P Q n (m + 1) v (V, W) B at he
  dsimp only [V] at he
  rw [right_replace_insert] at he
  refine he.trans ?_
  rw [AtomicShiftObservation.rightLeakObserved_eq P Q n (m + 1) v (V, W) B (by omega)]
  apply congrArg (stripRight (m + 1))
  funext d
  exact (transferTensorRight_joint n m (rightTensorFamily P Q v p q n (m + 1) B C U) d).symm

end ProjectiveTwistorEinsteinGerms.ActualUpperInputComposition
end
