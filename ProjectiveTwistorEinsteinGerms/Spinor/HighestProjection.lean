module

public import ProjectiveTwistorEinsteinGerms.Spinor.HighestKernel

/-!
# The actual separately averaged free projection

Both permutation sums are divided by their factorial cardinalities. The
projection is the identity on the original tensor inputs, in either chirality.
The adapter from ordered curvature derivatives to the input array is separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.HighestSpinor

open FixedTangent Spinor Equiv
open scoped BigOperators

def average {r : ℕ} (T : Array r) : Array r := fun u p =>
  (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
    ∑ σ : Perm (Slots r), ∑ τ : Perm (Fin r), T (u ∘ σ) (p ∘ τ)

theorem average_unprimed {r : ℕ} (T : Array r) (π : Perm (Slots r)) u p :
    average T (u ∘ π) p = average T u p := by
  unfold average
  congr 1
  exact Fintype.sum_bijective (π * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨π⁻¹ * σ, by simp⟩⟩ _ _ (fun _ => rfl)

theorem average_primed {r : ℕ} (T : Array r) (π : Perm (Fin r)) u p :
    average T u (p ∘ π) = average T u p := by
  unfold average
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact Fintype.sum_bijective (π * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun τ => ⟨π⁻¹ * τ, by simp⟩⟩ _ _ (fun _ => rfl)

theorem average_compatible {r : ℕ} (T : Array r) : Compatible r (average T) where
  weyl_perm τ u p := average_unprimed T _ u p
  paired_perm σ u p :=
    (average_unprimed T _ u (p ∘ σ)).trans (average_primed T σ u p)
  trace_zero i k u p :=
    trace_zero_of_slot_swap (fun v => average T v p) (i := Sum.inl i) (j := Sum.inr k)
      (by simp) (fun v => average_unprimed T _ v p) u

theorem average_eq {r : ℕ} {T : Array r} (h : Compatible r T) : average T = T := by
  funext u p
  have hf (σ : Perm (Slots r)) (τ : Perm (Fin r)) : T (u ∘ σ) (p ∘ τ) = T u p :=
    (h.unprimed_permutation σ u (p ∘ τ)).trans (h.primed_permutation τ u p)
  have hn : ((r + 4).factorial : ℂ) * (r.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp only [average, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_sum, Fintype.card_fin]
  rw [← mul_assoc ((r + 4).factorial : ℂ) (r.factorial : ℂ) (T u p),
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem average_idempotent {r : ℕ} (T : Array r) : average (average T) = average T :=
  average_eq (average_compatible T)

def plusProjection {r : ℕ} (T : Array r) : FreePlus ℂ r := inputOf (average T)

theorem plusProjection_ofInput {r : ℕ} (U : FreePlus ℂ r) :
    plusProjection (ofInput U) = U := by
  unfold plusProjection
  rw [average_eq (ofInput_compatible U), inputOf_ofInput]

theorem ofInput_plusProjection {r : ℕ} (T : Array r) :
    ofInput (plusProjection T) = average T := ofInput_inputOf (average_compatible T)

def minusProjection {r : ℕ} (T : Array r) : FreeMinus ℂ r :=
  (TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))).symm
    (plusProjection T)

theorem minusProjection_ofNegative {r : ℕ} (U : FreeMinus ℂ r) :
    minusProjection (ofNegative U) = U := by
  unfold minusProjection ofNegative
  rw [plusProjection_ofInput, LinearEquiv.symm_apply_apply]

end ProjectiveTwistorEinsteinGerms.HighestSpinor
