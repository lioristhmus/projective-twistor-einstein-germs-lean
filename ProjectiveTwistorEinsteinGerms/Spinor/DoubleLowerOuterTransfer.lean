module

public import ProjectiveTwistorEinsteinGerms.Spinor.ChosenLowerOuterOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DoubleLowerOuterTransfer

open FixedTangent Spinor MvPolynomial BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift MixedLowerReplacement
open scoped BigOperators

theorem contract_two_commute (F : SpinIndex → SpinIndex → BiPoly) :
    contractRight (fun d => contractLeft (fun c => F c d)) =
      contractLeft (fun c => contractRight (fun d => F c d)) := by
  simp only [contractLeft, contractRight]
  ring

private theorem ratio_mass_le (e l : ℕ) (he : e ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    ((e : ℝ) / ((l + 1 : ℕ) : ℝ)) * x ≤ x := by
  have hE : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have hd : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hc : (e : ℝ) / ((l + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (hE.trans hd)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hx

/-- Chosen left opening FIRST, then the other input's original upper.
The resulting coefficient is the literal two-free-index contracted source. -/
theorem left_then_right_shift {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hp : p v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (Function.update p v k) (Function.update q v (q v + 1)) (N + 1) (M + 1),
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget (Function.update p v k) (Function.update q v (q v + 1)) (N + 1) (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v + 1)),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v (q v + 1)
            (innerLeft p v k (q v + 1) W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp (rightUpper k (q v) W d) c)))) := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.left_exists p q v k N M hp hbudget B
  obtain ⟨T, ht, htm⟩ := AtomicSlotMass.shiftRight_exists v S
  refine ⟨T, htm.trans hm, ?_, ?_⟩
  · rw [OppositeContractionTransport.shifted_right_budget]; exact hb
  · intro U W
    have h := ht (baseLeft p q U v k, innerLeft p v k (q v + 1) W)
    change jointDiagonal (N + 1) (M + 1) (T.val
      (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v (q v + 1)
        (innerLeft p v k (q v + 1) W))) =
      contractRight (fun d => jointDiagonal (N + 1) M (S.val
        (upperReplacementRight (Function.update p v k) q (baseLeft p q U v k) v
          (innerLeft p v k (q v + 1) W) d))) at h
    refine h.trans ?_
    apply congrArg contractRight
    funext d
    rw [ChosenLowerOuterOpening.upper_replace_left]
    exact hs U (rightUpper k (q v) W d)

theorem right_then_left_shift {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hq : q v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v k) (N + 1) (M + 1),
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget (Function.update p v (p v + 1)) (Function.update q v k) (N + 1) (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) k),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v (p v + 1)
            (innerRight q v (p v + 1) k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d)))) := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.right_exists p q v k N M hq hbudget B
  obtain ⟨T, ht, htm⟩ := AtomicSlotMass.shiftLeft_exists v S
  refine ⟨T, htm.trans hm, ?_, ?_⟩
  · rw [OppositeContractionTransport.shifted_left_budget]; exact hb
  · intro U W
    have h := ht (baseRight p q U v k, innerRight q v (p v + 1) k W)
    change jointDiagonal (N + 1) (M + 1) (T.val
      (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v (p v + 1)
        (innerRight q v (p v + 1) k W))) =
      contractLeft (fun c => jointDiagonal N (M + 1) (S.val
        (upperReplacementLeft p (Function.update q v k) (baseRight p q U v k) v
          (innerRight q v (p v + 1) k W) c))) at h
    refine h.trans ?_
    apply congrArg contractLeft
    funext c
    rw [ChosenLowerOuterOpening.upper_replace_right]
    exact hs U (leftUpper (p v) k W c)

theorem left_then_right_open {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l N M : ℕ) (hp : p v = k + 1) (hq : q v = l + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (Function.update p v k) (Function.update q v l) (N + 1) (M + 1),
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget (Function.update p v k) (Function.update q v l) (N + 1) (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k l),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v l
            (innerLeft p v k l W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c)))) := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.left_exists p q v k N M hp hbudget B
  obtain ⟨T, ht, htm⟩ := AtomicOpeningMass.openingRight_exists v l hq S
  refine ⟨T, htm.trans ((ratio_mass_le _ l hb _ (atomicMass_nonneg S)).trans hm), ?_, ?_⟩
  · exact OneEdgeSubstitutionMass.opened_right_budget _ q v l (N + 1) M hq
      (by change edgeBudget (Function.update p v k) q (N + 1) M ≤ 2; omega)
  · intro U W
    have h := ht (baseLeft p q U v k, innerLeft p v k l W)
    change jointDiagonal (N + 1) (M + 1) (T.val
      (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v l
        (innerLeft p v k l W))) =
      contractRight (fun d => jointDiagonal (N + 1) M (S.val
        (lowerReplacementRight (Function.update p v k) q (baseLeft p q U v k) v l hq
          (innerLeft p v k l W) d))) at h
    refine h.trans ?_
    apply congrArg contractRight
    funext d
    rw [lower_replace_left]
    exact hs U (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d))

theorem right_then_left_open {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (l k N M : ℕ) (hp : p v = l + 1) (hq : q v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (Function.update p v l) (Function.update q v k) (N + 1) (M + 1),
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget (Function.update p v l) (Function.update q v k) (N + 1) (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ l k),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v l
            (innerRight q v l k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d)))) := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.right_exists p q v k N M hq hbudget B
  obtain ⟨T, ht, htm⟩ := AtomicOpeningMass.openingLeft_exists v l hp S
  refine ⟨T, htm.trans ((ratio_mass_le _ l hb _ (atomicMass_nonneg S)).trans hm), ?_, ?_⟩
  · exact OneEdgeSubstitutionMass.opened_left_budget p _ v l N (M + 1) hp
      (by change edgeBudget p (Function.update q v k) N (M + 1) ≤ 2; omega)
  · intro U W
    have h := ht (baseRight p q U v k, innerRight q v l k W)
    change jointDiagonal (N + 1) (M + 1) (T.val
      (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v l
        (innerRight q v l k W))) =
      contractLeft (fun c => jointDiagonal N (M + 1) (S.val
        (lowerReplacement p (Function.update q v k) (baseRight p q U v k) v l hp
          (innerRight q v l k W) c))) at h
    refine h.trans ?_
    apply congrArg contractLeft
    funext c
    rw [lower_replace_right]
    exact hs U (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c))

end ProjectiveTwistorEinsteinGerms.DoubleLowerOuterTransfer
end
