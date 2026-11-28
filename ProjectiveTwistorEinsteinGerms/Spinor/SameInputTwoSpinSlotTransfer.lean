module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingPositionInput
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicSlotMass
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualJstarPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SameInputTwoSpinSlotTransfer

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open FixedValenceShiftAtoms AtomicShiftObservation AtomicSlotMass ActualContractionTensor
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift TensorUpperIsometry
open BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open OriginalLeadingHermitianBound OriginalLeadingPositionInput
open ActualSpencerFullTensor ActualSpencerAdjoint OriginalUpperRowsTensorBridge ActualJstarPolynomial
open scoped BigOperators

/-- Raise BOTH physical ranks at the SAME original input. The temporary
zero at that slot is overwritten before evaluation and is not a new input
or a restriction on the freely chosen full higher tensor. -/
def replaceBothInputs {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    ∀ i, MixedInput ℂ (Function.update p v (p v + 1) i)
      (Function.update q v (q v + 1) i) :=
  replaceInputFamilyRight (Function.update p v (p v + 1)) q
    (replaceInputFamily p q U v (p v + 1) 0) v (q v + 1)
    (castTensor (Function.update_self v (p v + 1) p).symm rfl W)

theorem joint_replaceBothInputs {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    (fun i => jointDiagonal (Function.update p v (p v + 1) i)
      (Function.update q v (q v + 1) i) (replaceBothInputs p q U v W i)) =
        Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
          (jointDiagonal (p v + 1) (q v + 1) W) := by
  let L := Function.update p v (p v + 1)
  let Z := replaceInputFamily p q U v (p v + 1) 0
  let W' : MixedInput ℂ (L v) (q v + 1) :=
    castTensor (Function.update_self v (p v + 1) p).symm rfl W
  have hr := joint_replaceInputFamilyRight L q Z v (q v + 1) W'
  have hl := joint_replaceInputFamily p q U v (p v + 1) (0 : MixedInput ℂ (p v + 1) (q v))
  have hw : jointDiagonal (L v) (q v + 1) W' = jointDiagonal (p v + 1) (q v + 1) W :=
    cast_joint _ rfl W
  change (fun i => jointDiagonal (L i) (Function.update q v (q v + 1) i)
    (replaceInputFamilyRight L q Z v (q v + 1) W' i)) = _
  rw [hr, hl, hw]
  funext i
  by_cases hi : i = v
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]

/-- These tests cover EVERY independent full raised input family. -/
theorem replaceBothInputs_surjective {a : ℕ} (p q : Fin a → ℕ) (v : Fin a)
    (V : ∀ i, MixedInput ℂ (Function.update p v (p v + 1) i)
      (Function.update q v (q v + 1) i)) :
    ∃ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) (q v + 1)),
      replaceBothInputs p q U v W = V := by
  let U : ∀ i, MixedInput ℂ (p i) (q i) := fun i =>
    if hi : i = v then 0 else castTensor (Function.update_of_ne hi (p v + 1) p)
      (Function.update_of_ne hi (q v + 1) q) (V i)
  let W := castTensor (Function.update_self v (p v + 1) p)
    (Function.update_self v (q v + 1) q) (V v)
  refine ⟨U, W, ?_⟩
  funext i
  apply joint_diagonal_injective _ _
  rw [congrFun (joint_replaceBothInputs p q U v W) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self]
    exact cast_joint _ _ (V v)
  · rw [Function.update_of_ne hi]
    simpa only [U, dite_eq_right hi] using
      cast_joint (Function.update_of_ne hi (p v + 1) p)
        (Function.update_of_ne hi (q v + 1) q) (V i)

theorem upperRight_after_left_zero {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) (d : SpinIndex) :
    upperReplacementRight (Function.update p v (p v + 1)) q
        (replaceInputFamily p q U v (p v + 1) 0) v
        (castTensor (Function.update_self v (p v + 1) p).symm rfl W) d =
      replaceInputFamily p q U v (p v + 1) (rightUpper (p v + 1) (q v) W d) := by
  let L := Function.update p v (p v + 1)
  let Z := replaceInputFamily p q U v (p v + 1) 0
  let W' : MixedInput ℂ (L v) (q v + 1) :=
    castTensor (Function.update_self v (p v + 1) p).symm rfl W
  have hr := joint_upperReplacementRight L q Z v W' d
  have hl := joint_replaceInputFamily p q U v (p v + 1) (0 : MixedInput ℂ (p v + 1) (q v))
  have hs := joint_replaceInputFamily p q U v (p v + 1) (rightUpper (p v + 1) (q v) W d)
  have hw : jointDiagonal (L v) (q v + 1) W' = jointDiagonal (p v + 1) (q v + 1) W :=
    cast_joint _ rfl W
  have hj : (fun i => jointDiagonal (L i) (q i) (upperReplacementRight L q Z v W' d i)) =
      (fun i => jointDiagonal (L i) (q i)
        (replaceInputFamily p q U v (p v + 1) (rightUpper (p v + 1) (q v) W d) i)) := by
    rw [hr, hs, hl, hw, joint_rightUpper]
    funext i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  funext i
  apply joint_diagonal_injective _ _
  exact congrFun hj i

theorem upperLeft_right_is_basis {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) (c d : SpinIndex) :
    upperReplacementLeft p q U v (rightUpper (p v + 1) (q v) W d) c =
      Function.update U v (basisInsertion (c, d) (p v) (q v) W) := by
  exact congrArg (fun X => Function.update U v X)
    (basisInsertion_upper_left_right (c, d) (p v) (q v) W).symm

/-- Composition of the established one-spin observations on the SAME
original input. The premises are discharged by the constructed shift/leak
coefficients below, rather than added to the original recursion. -/
theorem compose_left_shift_right {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (n m k : ℕ)
    (B : CoefficientMap p q n m)
    (S : CoefficientMap (Function.update p v (p v + 1)) q (n + 1) m)
    (T : CoefficientMap (Function.update p v (p v + 1))
      (Function.update q v (q v + 1)) (n + 1) k)
    (Φ : (SpinIndex → BiPoly) → BiPoly)
    (hS : ∀ uw, leftObservation p q (n + 1) m v uw S = leftShiftObserved p q n m v uw B)
    (hT : ∀ uw, rightObservation (Function.update p v (p v + 1)) q (n + 1) k v uw T =
      Φ (fun d => jointDiagonal (n + 1) m
        (S (upperReplacementRight (Function.update p v (p v + 1)) q uw.1 v uw.2 d))))
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    jointDiagonal (n + 1) k (T (replaceBothInputs p q U v W)) =
      Φ (fun d => contractLeft (fun c => jointDiagonal n m
        (B (Function.update U v (basisInsertion (c, d) (p v) (q v) W))))) := by
  let L := Function.update p v (p v + 1)
  let Z := replaceInputFamily p q U v (p v + 1) 0
  let W' : MixedInput ℂ (L v) (q v + 1) :=
    castTensor (Function.update_self v (p v + 1) p).symm rfl W
  have hSd (d : SpinIndex) :
      jointDiagonal (n + 1) m (S (upperReplacementRight L q Z v W' d)) =
        contractLeft (fun c => jointDiagonal n m
          (B (Function.update U v (basisInsertion (c, d) (p v) (q v) W)))) := by
    have he := hS (U, rightUpper (p v + 1) (q v) W d)
    change jointDiagonal (n + 1) m
      (S (replaceInputFamily p q U v (p v + 1) (rightUpper (p v + 1) (q v) W d))) =
        contractLeft (fun c => jointDiagonal n m
          (B (upperReplacementLeft p q U v (rightUpper (p v + 1) (q v) W d) c))) at he
    have hi := congrArg (fun X => jointDiagonal (n + 1) m (S X))
      (upperRight_after_left_zero p q U v W d)
    exact hi.trans (he.trans (congrArg contractLeft (funext (fun c =>
      congrArg (fun X => jointDiagonal n m (B X)) (upperLeft_right_is_basis p q U v W c d)))))
  have he := hT (Z, W')
  change jointDiagonal (n + 1) k
    (T (replaceInputFamilyRight L q Z v (q v + 1) W')) =
      Φ (fun d => jointDiagonal (n + 1) m (S (upperReplacementRight L q Z v W' d))) at he
  exact he.trans (congrArg Φ (funext hSd))

/-- Exact original double shift: SAME graph spans, original ordered
input position and coefficient ONE. The SAME infimum mass cannot increase. -/
theorem shift_both_exists {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (v : Fin a)
    (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n + 1) (m + 1),
      (∀ U W, jointDiagonal (n + 1) (m + 1) (T.val (replaceBothInputs p q U v W)) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal n m
          (B.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W)))))) ∧
      atomicMass T ≤ atomicMass B := by
  obtain ⟨S, hS, hmS⟩ := AtomicSlotMass.shiftLeft_exists v B
  obtain ⟨T, hT, hmT⟩ := AtomicSlotMass.shiftRight_exists v S
  refine ⟨T, ?_, hmT.trans hmS⟩
  exact compose_left_shift_right p q v n m (m + 1) B.val S.val T.val contractRight hS (fun uw => hT uw)

/-- The actual mixed shift/leak coefficient and original inverse output
degree gain, all on the SAME raised original input and infimum mass. -/
theorem shift_left_leak_right_exists {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (v : Fin a)
    (hm : 0 < m) (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n + 1) (m - 1),
      (∀ U W, jointDiagonal (n + 1) (m - 1) (T.val (replaceBothInputs p q U v W)) =
        -((m : ℂ))⁻¹ • stripRight m (fun d => contractLeft (fun c => jointDiagonal n m
          (B.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W)))))) ∧
      atomicMass T ≤ (1 / ((m + 1 : ℕ) : ℝ)) * atomicMass B := by
  obtain ⟨S, hS, hmS⟩ := AtomicSlotMass.shiftLeft_exists v B
  obtain ⟨T, hT, hmT⟩ := AtomicSlotMass.leakRight_exists v hm S
  refine ⟨T, ?_, hmT.trans (mul_le_mul_of_nonneg_left hmS (by positivity))⟩
  exact compose_left_shift_right p q v n m (m - 1) B.val S.val T.val
    (fun F => -((m : ℂ))⁻¹ • stripRight m F) hS (fun uw => hT uw)

/-- The double shift IS the actual original Jstar tau prefix of the
bare coefficient's leading source, not a source field assumption. Raw
ABC restorations and the complete linear mass matrix are separate gates. -/
theorem shift_both_actual_Jstar_exists {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (v : Fin a)
    (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n + 1) (m + 1),
      (∀ U W ab, T.val (replaceBothInputs p q U v W) =
        JAdjointInput n m (tau n m (doubleReadout n m
          (fun cd _ => B.val (Function.update U v (basisInsertion cd (p v) (q v) W))))) ab) ∧
      atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hm⟩ := shift_both_exists v B
  refine ⟨T, ?_, hm⟩
  intro U W ab
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [hT U W, joint_JAdjoint_tau]
  simp only [contractRight, contractLeft, Fin.sum_univ_two]
  ring

/-- Reversing the two input-rank replacements gives exactly the SAME
full input family. Both overwritten temporary entries are immaterial. -/
theorem replaceLeft_after_right_zero_eq_both {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    replaceInputFamily p (Function.update q v (q v + 1))
        (replaceInputFamilyRight p q U v (q v + 1) 0) v (p v + 1)
        (castTensor rfl (Function.update_self v (q v + 1) q).symm W) =
      replaceBothInputs p q U v W := by
  let R := Function.update q v (q v + 1)
  let Z := replaceInputFamilyRight p q U v (q v + 1) 0
  let W' : MixedInput ℂ (p v + 1) (R v) :=
    castTensor rfl (Function.update_self v (q v + 1) q).symm W
  have hl := joint_replaceInputFamily p R Z v (p v + 1) W'
  have hr := joint_replaceInputFamilyRight p q U v (q v + 1) (0 : MixedInput ℂ (p v) (q v + 1))
  have hw : jointDiagonal (p v + 1) (R v) W' = jointDiagonal (p v + 1) (q v + 1) W :=
    cast_joint rfl _ W
  have hj : (fun i => jointDiagonal (Function.update p v (p v + 1) i) (R i)
      (replaceInputFamily p R Z v (p v + 1) W' i)) =
        (fun i => jointDiagonal (Function.update p v (p v + 1) i)
          (Function.update q v (q v + 1) i) (replaceBothInputs p q U v W i)) := by
    rw [hl, joint_replaceBothInputs, hr, hw]
    funext i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  funext i
  apply joint_diagonal_injective _ _
  exact congrFun hj i

theorem upperLeft_after_right_zero {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) (c : SpinIndex) :
    upperReplacementLeft p (Function.update q v (q v + 1))
        (replaceInputFamilyRight p q U v (q v + 1) 0) v
        (castTensor rfl (Function.update_self v (q v + 1) q).symm W) c =
      replaceInputFamilyRight p q U v (q v + 1) (leftUpper (p v) (q v + 1) W c) := by
  let R := Function.update q v (q v + 1)
  let Z := replaceInputFamilyRight p q U v (q v + 1) 0
  let W' : MixedInput ℂ (p v + 1) (R v) :=
    castTensor rfl (Function.update_self v (q v + 1) q).symm W
  have hl := joint_upperReplacementLeft p R Z v W' c
  have hr := joint_replaceInputFamilyRight p q U v (q v + 1) (0 : MixedInput ℂ (p v) (q v + 1))
  have hs := joint_replaceInputFamilyRight p q U v (q v + 1) (leftUpper (p v) (q v + 1) W c)
  have hw : jointDiagonal (p v + 1) (R v) W' = jointDiagonal (p v + 1) (q v + 1) W :=
    cast_joint rfl _ W
  have hj : (fun i => jointDiagonal (p i) (R i) (upperReplacementLeft p R Z v W' c i)) =
      (fun i => jointDiagonal (p i) (R i)
        (replaceInputFamilyRight p q U v (q v + 1) (leftUpper (p v) (q v + 1) W c) i)) := by
    rw [hl, hs, hr, hw, joint_leftUpper]
    funext i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  funext i
  apply joint_diagonal_injective _ _
  exact congrFun hj i

theorem upperRight_left_is_basis {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v + 1)) (c d : SpinIndex) :
    upperReplacementRight p q U v (leftUpper (p v) (q v + 1) W c) d =
      Function.update U v (basisInsertion (c, d) (p v) (q v) W) := by
  exact congrArg (fun X => Function.update U v X)
    (basisInsertion_upper_right_left (c, d) (p v) (q v) W).symm

theorem compose_right_shift_left {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (n m k : ℕ)
    (B : CoefficientMap p q n m)
    (S : CoefficientMap p (Function.update q v (q v + 1)) n (m + 1))
    (T : CoefficientMap (Function.update p v (p v + 1))
      (Function.update q v (q v + 1)) k (m + 1))
    (Φ : (SpinIndex → BiPoly) → BiPoly)
    (hS : ∀ uw, rightObservation p q n (m + 1) v uw S = rightShiftObserved p q n m v uw B)
    (hT : ∀ uw, leftObservation p (Function.update q v (q v + 1)) k (m + 1) v uw T =
      Φ (fun c => jointDiagonal n (m + 1)
        (S (upperReplacementLeft p (Function.update q v (q v + 1)) uw.1 v uw.2 c))))
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) (q v + 1)) :
    jointDiagonal k (m + 1) (T (replaceBothInputs p q U v W)) =
      Φ (fun c => contractRight (fun d => jointDiagonal n m
        (B (Function.update U v (basisInsertion (c, d) (p v) (q v) W))))) := by
  let R := Function.update q v (q v + 1)
  let Z := replaceInputFamilyRight p q U v (q v + 1) 0
  let W' : MixedInput ℂ (p v + 1) (R v) :=
    castTensor rfl (Function.update_self v (q v + 1) q).symm W
  have hSc (c : SpinIndex) :
      jointDiagonal n (m + 1) (S (upperReplacementLeft p R Z v W' c)) =
        contractRight (fun d => jointDiagonal n m
          (B (Function.update U v (basisInsertion (c, d) (p v) (q v) W)))) := by
    have he := hS (U, leftUpper (p v) (q v + 1) W c)
    change jointDiagonal n (m + 1)
      (S (replaceInputFamilyRight p q U v (q v + 1) (leftUpper (p v) (q v + 1) W c))) =
        contractRight (fun d => jointDiagonal n m
          (B (upperReplacementRight p q U v (leftUpper (p v) (q v + 1) W c) d))) at he
    have hi := congrArg (fun X => jointDiagonal n (m + 1) (S X))
      (upperLeft_after_right_zero p q U v W c)
    exact hi.trans (he.trans (congrArg contractRight (funext (fun d =>
      congrArg (fun X => jointDiagonal n m (B X)) (upperRight_left_is_basis p q U v W c d)))))
  have he := hT (Z, W')
  change jointDiagonal k (m + 1)
    (T (replaceInputFamily p R Z v (p v + 1) W')) =
      Φ (fun c => jointDiagonal n (m + 1) (S (upperReplacementLeft p R Z v W' c))) at he
  have hi := congrArg (fun X => jointDiagonal k (m + 1) (T X))
    (replaceLeft_after_right_zero_eq_both p q U v W).symm
  exact hi.trans (he.trans (congrArg Φ (funext hSc)))

/-- The opposite mixed operation retains the original unprimed inverse
degree, not a new common or rescaled mass. -/
theorem shift_right_leak_left_exists {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (v : Fin a)
    (hn : 0 < n) (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v (q v + 1))
        (n - 1) (m + 1),
      (∀ U W, jointDiagonal (n - 1) (m + 1) (T.val (replaceBothInputs p q U v W)) =
        -((n : ℂ))⁻¹ • stripLeft n (fun c => contractRight (fun d => jointDiagonal n m
          (B.val (Function.update U v (basisInsertion (c, d) (p v) (q v) W)))))) ∧
      atomicMass T ≤ (1 / ((n + 1 : ℕ) : ℝ)) * atomicMass B := by
  obtain ⟨S, hS, hmS⟩ := AtomicSlotMass.shiftRight_exists v B
  obtain ⟨T, hT, hmT⟩ := AtomicSlotMass.leakLeft_exists v hn S
  refine ⟨T, ?_, hmT.trans (mul_le_mul_of_nonneg_left hmS (by positivity))⟩
  exact compose_right_shift_left p q v n m (n - 1) B.val S.val T.val
    (fun F => -((n : ℂ))⁻¹ • stripLeft n F) hS (fun uw => hT uw)

end ProjectiveTwistorEinsteinGerms.SameInputTwoSpinSlotTransfer
end
