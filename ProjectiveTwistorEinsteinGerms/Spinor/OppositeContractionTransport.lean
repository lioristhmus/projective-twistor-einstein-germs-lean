module

public import ProjectiveTwistorEinsteinGerms.Spinor.MixedLowerReplacement
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicOpeningMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OppositeContractionTransport

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift MixedLowerReplacement
open scoped BigOperators

theorem shifted_right_budget {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (N M : ℕ) :
    edgeBudget p (Function.update q v (q v + 1)) N (M + 1) = edgeBudget p q N M := by
  have hs := ContractionOutputDegree.sum_updated_degree
    (Function.update q v (q v + 1)) v (q v) (Function.update_self v (q v + 1) q)
  have he : Function.update (Function.update q v (q v + 1)) v (q v) = q := by
    funext i
    by_cases hi : i = v <;> simp [hi]
  rw [he] at hs
  change (∑ i, q i) + 1 = ∑ i, Function.update q v (q v + 1) i at hs
  unfold edgeBudget
  omega

theorem shifted_left_budget {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (N M : ℕ) :
    edgeBudget (Function.update p v (p v + 1)) q (N + 1) M = edgeBudget p q N M := by
  have hs := ContractionOutputDegree.sum_updated_degree
    (Function.update p v (p v + 1)) v (p v) (Function.update_self v (p v + 1) p)
  have he : Function.update (Function.update p v (p v + 1)) v (p v) = p := by
    funext i
    by_cases hi : i = v <;> simp [hi]
  rw [he] at hs
  change (∑ i, p i) + 1 = ∑ i, Function.update p v (p v + 1) i at hs
  unfold edgeBudget
  omega

/-- Original upper inclusion on the other input factor, contracted FIRST.
The exact source is evaluated on arbitrary original full mixed inputs. -/
theorem right_shift_through_left_lower {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (k N M : ℕ) (hp : p v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 1) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan p (Function.update q v (q v + 1)) N (M + 1),
      atomicMass S ≤ atomicMass B ∧
      edgeBudget p (Function.update q v (q v + 1)) N (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v + 1)) (c : SpinIndex),
        jointDiagonal N (M + 1) (S.val (lowerReplacement p (Function.update q v (q v + 1))
          (baseRight p q U v (q v + 1)) v k hp (innerRight q v k (q v + 1) W) c)) =
        contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp (rightUpper k (q v) W d) c))) := by
  obtain ⟨S, hS, hm⟩ := AtomicSlotMass.shiftRight_exists v B
  refine ⟨S, hm, ?_, ?_⟩
  · rw [shifted_right_budget]; exact hbudget
  · intro U W c
    rw [lower_replace_right]
    have h := hS (U, castTensor hp.symm rfl (TensorLowerNorm.lower k (q v + 1) W c))
    change jointDiagonal N (M + 1) (S.val (replaceInputFamilyRight p q U v (q v + 1)
      (castTensor hp.symm rfl (TensorLowerNorm.lower k (q v + 1) W c)))) =
      contractRight (fun d => jointDiagonal N M (B.val (upperReplacementRight p q U v
        (castTensor hp.symm rfl (TensorLowerNorm.lower k (q v + 1) W c)) d))) at h
    refine h.trans ?_
    apply congrArg contractRight
    funext d
    exact congrArg (fun V => jointDiagonal N M (B.val V))
      (MixedSpinSlotOperations.replacement_lower_upper_right p q U v k hp W c d).symm

theorem left_shift_through_right_lower {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (k N M : ℕ) (hq : q v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 1) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan (Function.update p v (p v + 1)) q (N + 1) M,
      atomicMass S ≤ atomicMass B ∧
      edgeBudget (Function.update p v (p v + 1)) q (N + 1) M ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) k) (d : SpinIndex),
        jointDiagonal (N + 1) M (S.val (lowerReplacementRight (Function.update p v (p v + 1)) q
          (baseLeft p q U v (p v + 1)) v k hq (innerLeft p v (p v + 1) k W) d)) =
        contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d))) := by
  obtain ⟨S, hS, hm⟩ := AtomicSlotMass.shiftLeft_exists v B
  refine ⟨S, hm, ?_, ?_⟩
  · rw [shifted_left_budget]; exact hbudget
  · intro U W d
    rw [lower_replace_left]
    have h := hS (U, castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v + 1) k W d))
    change jointDiagonal (N + 1) M (S.val (replaceInputFamily p q U v (p v + 1)
      (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v + 1) k W d)))) =
      contractLeft (fun c => jointDiagonal N M (B.val (upperReplacementLeft p q U v
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v + 1) k W d)) c))) at h
    refine h.trans ?_
    apply congrArg contractLeft
    funext c
    exact congrArg (fun V => jointDiagonal N M (B.val V))
      (MixedSpinSlotOperations.replacement_lower_upper_left p q U v k hq W c d).symm

/-- The original raw lower inclusion on the other factor is also removed
first. Its original opening mass is at most one under the bare valence budget. -/
theorem right_open_through_left_lower {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (k l N M : ℕ) (hp : p v = k + 1) (hq : q v = l + 1)
    (hbudget : edgeBudget p q N M ≤ 1) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan p (Function.update q v l) N (M + 1),
      atomicMass S ≤ atomicMass B ∧ edgeBudget p (Function.update q v l) N (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k l) (c : SpinIndex),
        jointDiagonal N (M + 1) (S.val (lowerReplacement p (Function.update q v l)
          (baseRight p q U v l) v k hp (innerRight q v k l W) c)) =
        contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c))) := by
  obtain ⟨S, hS, hm⟩ := AtomicOpeningMass.openingRight_exists v l hq B
  have hE : (edgeBudget p q N M : ℝ) ≤ 1 := by exact_mod_cast hbudget
  have hd : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hc : (edgeBudget p q N M : ℝ) / ((l + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).2 (hE.trans hd)
  refine ⟨S, ?_, ?_, ?_⟩
  · exact hm.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc (atomicMass_nonneg B))
  · exact OneEdgeSubstitutionMass.opened_right_budget p q v l N M hq
      (by change edgeBudget p q N M ≤ 2; omega)
  · intro U W c
    rw [lower_replace_right]
    have h := hS (U, castTensor hp.symm rfl (TensorLowerNorm.lower k l W c))
    change jointDiagonal N (M + 1) (S.val (replaceInputFamilyRight p q U v l
      (castTensor hp.symm rfl (TensorLowerNorm.lower k l W c)))) =
      contractRight (fun d => jointDiagonal N M (B.val (lowerReplacementRight p q U v l hq
        (castTensor hp.symm rfl (TensorLowerNorm.lower k l W c)) d))) at h
    refine h.trans ?_
    apply congrArg contractRight
    funext d
    exact congrArg (fun V => jointDiagonal N M (B.val V))
      (MixedSpinSlotOperations.replacement_lower_both p q U v k l hp hq W c d).symm

theorem left_open_through_right_lower {a : ℕ} (p q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (l k N M : ℕ) (hp : p v = l + 1) (hq : q v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 1) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan (Function.update p v l) q (N + 1) M,
      atomicMass S ≤ atomicMass B ∧ edgeBudget (Function.update p v l) q (N + 1) M ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ l k) (d : SpinIndex),
        jointDiagonal (N + 1) M (S.val (lowerReplacementRight (Function.update p v l) q
          (baseLeft p q U v l) v k hq (innerLeft p v l k W) d)) =
        contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d))) := by
  obtain ⟨S, hS, hm⟩ := AtomicOpeningMass.openingLeft_exists v l hp B
  have hE : (edgeBudget p q N M : ℝ) ≤ 1 := by exact_mod_cast hbudget
  have hd : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hc : (edgeBudget p q N M : ℝ) / ((l + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).2 (hE.trans hd)
  refine ⟨S, ?_, ?_, ?_⟩
  · exact hm.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc (atomicMass_nonneg B))
  · exact OneEdgeSubstitutionMass.opened_left_budget p q v l N M hp
      (by change edgeBudget p q N M ≤ 2; omega)
  · intro U W d
    rw [lower_replace_left]
    have h := hS (U, castTensor rfl hq.symm (TensorRightLowerNorm.rightLower l k W d))
    change jointDiagonal (N + 1) M (S.val (replaceInputFamily p q U v l
      (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower l k W d)))) =
      contractLeft (fun c => jointDiagonal N M (B.val (lowerReplacement p q U v l hp
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower l k W d)) c))) at h
    refine h.trans ?_
    apply congrArg contractLeft
    funext c
    exact congrArg (fun V => jointDiagonal N M (B.val V))
      (MixedSpinSlotOperations.replacement_lower_both p q U v l k hp hq W c d)

end ProjectiveTwistorEinsteinGerms.OppositeContractionTransport
end
