module

public import ProjectiveTwistorEinsteinGerms.Spinor.FixedValenceShiftAtoms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicShiftObservation

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms ActualContractionTensor
open BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift TensorAverageAdjoint

theorem replacementLeft_surjective {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k : ℕ)
    (V : ∀ i, MixedInput ℂ (Function.update p v k i) (q i)) :
    ∃ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v)),
      replaceInputFamily p q U v k W = V := by
  let U : ∀ i, MixedInput ℂ (p i) (q i) := fun i =>
    if hi : i = v then 0 else castTensor (Function.update_of_ne hi k p) rfl (V i)
  let W : MixedInput ℂ k (q v) := castTensor (Function.update_self v k p) rfl (V v)
  refine ⟨U, W, ?_⟩
  funext i
  apply joint_diagonal_injective _ _
  rw [congrFun (joint_replaceInputFamily p q U v k W) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self]
    exact cast_joint (Function.update_self v k p) rfl (V v)
  · rw [Function.update_of_ne hi]
    simpa only [U, dite_eq_right hi] using cast_joint (Function.update_of_ne hi k p) rfl (V i)

theorem replacementRight_surjective {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k : ℕ)
    (V : ∀ i, MixedInput ℂ (p i) (Function.update q v k i)) :
    ∃ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v) k),
      replaceInputFamilyRight p q U v k W = V := by
  let U : ∀ i, MixedInput ℂ (p i) (q i) := fun i =>
    if hi : i = v then 0 else castTensor rfl (Function.update_of_ne hi k q) (V i)
  let W : MixedInput ℂ (p v) k := castTensor rfl (Function.update_self v k q) (V v)
  refine ⟨U, W, ?_⟩
  funext i
  apply joint_diagonal_injective _ _
  rw [congrFun (joint_replaceInputFamilyRight p q U v k W) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self]
    exact cast_joint rfl (Function.update_self v k q) (V v)
  · rw [Function.update_of_ne hi]
    simpa only [U, dite_eq_right hi] using cast_joint rfl (Function.update_of_ne hi k q) (V i)

def coefficientEval {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) : CoefficientMap p q n m →ₗ[ℂ] BiPoly where
  toFun B := jointDiagonal n m (B U)
  map_add' B C := joint_add n m (B U) (C U)
  map_smul' z B := joint_smul n m z (B U)

abbrev LeftTests {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) :=
  (∀ i, MixedInput ℂ (p i) (q i)) × MixedInput ℂ (p v + 1) (q v)

abbrev RightTests {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) :=
  (∀ i, MixedInput ℂ (p i) (q i)) × MixedInput ℂ (p v) (q v + 1)

def leftObservation {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : LeftTests p q v) : CoefficientMap (Function.update p v (p v + 1)) q n m →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ (replaceInputFamily p q uw.1 v (p v + 1) uw.2)

def rightObservation {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : RightTests p q v) : CoefficientMap p (Function.update q v (q v + 1)) n m →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ (replaceInputFamilyRight p q uw.1 v (q v + 1) uw.2)

theorem leftObservation_separates {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (B C : CoefficientMap (Function.update p v (p v + 1)) q n m)
    (h : ∀ uw, leftObservation p q n m v uw B = leftObservation p q n m v uw C) : B = C := by
  apply MultilinearMap.ext
  intro V
  obtain ⟨U, W, hr⟩ := replacementLeft_surjective p q v (p v + 1) V
  apply joint_diagonal_injective n m
  have he := h (U, W)
  change jointDiagonal n m (B (replaceInputFamily p q U v (p v + 1) W)) =
    jointDiagonal n m (C (replaceInputFamily p q U v (p v + 1) W)) at he
  rwa [hr] at he

theorem rightObservation_separates {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (B C : CoefficientMap p (Function.update q v (q v + 1)) n m)
    (h : ∀ uw, rightObservation p q n m v uw B = rightObservation p q n m v uw C) : B = C := by
  apply MultilinearMap.ext
  intro V
  obtain ⟨U, W, hr⟩ := replacementRight_surjective p q v (q v + 1) V
  apply joint_diagonal_injective n m
  have he := h (U, W)
  change jointDiagonal n m (B (replaceInputFamilyRight p q U v (q v + 1) W)) =
    jointDiagonal n m (C (replaceInputFamilyRight p q U v (q v + 1) W)) at he
  rwa [hr] at he

def oldLeftFamily {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : LeftTests p q v) : CoefficientMap p q n m →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B c := jointDiagonal n m (B (upperReplacementLeft p q uw.1 v uw.2 c))
  map_add' B C := by funext c; exact joint_add n m _ _
  map_smul' z B := by funext c; exact joint_smul n m z _

def oldRightFamily {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : RightTests p q v) : CoefficientMap p q n m →ₗ[ℂ] (SpinIndex → BiPoly) where
  toFun B c := jointDiagonal n m (B (upperReplacementRight p q uw.1 v uw.2 c))
  map_add' B C := by funext c; exact joint_add n m _ _
  map_smul' z B := by funext c; exact joint_smul n m z _

def contractLeftLinear : (SpinIndex → BiPoly) →ₗ[ℂ] BiPoly where
  toFun := contractLeft
  map_add' A B := by simp only [contractLeft, Pi.add_apply, mul_add]; abel
  map_smul' z A := by simp only [contractLeft, Pi.smul_apply, mul_smul_comm, smul_add, RingHom.id_apply]

def contractRightLinear : (SpinIndex → BiPoly) →ₗ[ℂ] BiPoly where
  toFun := contractRight
  map_add' A B := by simp only [contractRight, Pi.add_apply, mul_add]; abel
  map_smul' z A := by simp only [contractRight, Pi.smul_apply, mul_smul_comm, smul_add, RingHom.id_apply]

def leftShiftObserved {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : LeftTests p q v) : CoefficientMap p q n m →ₗ[ℂ] BiPoly :=
  contractLeftLinear.comp (oldLeftFamily p q n m v uw)

def rightShiftObserved {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : RightTests p q v) : CoefficientMap p q n m →ₗ[ℂ] BiPoly :=
  contractRightLinear.comp (oldRightFamily p q n m v uw)

def leftLeakObserved {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : LeftTests p q v) : CoefficientMap p q n m →ₗ[ℂ] BiPoly :=
  -((n : ℂ))⁻¹ • (stripLeft n).comp (oldLeftFamily p q n m v uw)

def rightLeakObserved {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : RightTests p q v) : CoefficientMap p q n m →ₗ[ℂ] BiPoly :=
  -((m : ℂ))⁻¹ • (stripRight m).comp (oldRightFamily p q n m v uw)

theorem leftLeakObserved_eq {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : LeftTests p q v) (B : CoefficientMap p q n m) (hn : 0 < n) :
    leftLeakObserved p q n m v uw B =
      stripLeft n (transferLeft n (fun c =>
        jointDiagonal n m (B (upperReplacementLeft p q uw.1 v uw.2 c)))) :=
  (stripLeft_transfer n _ hn).symm

theorem rightLeakObserved_eq {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) (v : Fin a)
    (uw : RightTests p q v) (B : CoefficientMap p q n m) (hm : 0 < m) :
    rightLeakObserved p q n m v uw B =
      stripRight m (transferRight m (fun c =>
        jointDiagonal n m (B (upperReplacementRight p q uw.1 v uw.2 c)))) :=
  (stripRight_transfer m _ hm).symm

end ProjectiveTwistorEinsteinGerms.AtomicShiftObservation
end
