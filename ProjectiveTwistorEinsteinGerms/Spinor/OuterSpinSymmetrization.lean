module

public import ProjectiveTwistorEinsteinGerms.Spinor.NestedFreeProjection
public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OuterSpinSymmetrization

open FixedTangent Spinor Equiv
open scoped BigOperators

abbrev SlotArray (ι : Type*) := (ι → SpinIndex) → ℂ

def average {ι : Type*} [Fintype ι] (T : SlotArray ι) : SlotArray ι := by
  classical
  exact fun u => (Fintype.card (Perm ι) : ℂ)⁻¹ * ∑ π : Perm ι, T (u ∘ π)

def starAverage {ι : Type*} [Fintype ι] (T : SlotArray (Option ι)) : SlotArray (Option ι) := by
  classical
  exact fun u => (Fintype.card (Option ι) : ℂ)⁻¹ *
    ∑ k : Option ι, T (u ∘ swap none k)

theorem average_invariant {ι : Type*} [Fintype ι]
    (T : SlotArray ι) (π : Perm ι) (u : ι → SpinIndex) :
    average T (u ∘ π) = average T u := by
  classical
  unfold average
  congr 1
  exact Fintype.sum_bijective (π * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨π⁻¹ * σ, by simp⟩⟩ _ _ (fun _ => rfl)

theorem average_eq_self {ι : Type*} [Fintype ι] (T : SlotArray ι)
    (h : ∀ (π : Perm ι) u, T (u ∘ π) = T u) : average T = T := by
  classical
  have hc : (Fintype.card (Perm ι) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext u
  simp only [average, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem average_idempotent {ι : Type*} [Fintype ι] (T : SlotArray ι) :
    average (average T) = average T :=
  average_eq_self _ (average_invariant T)

/-- Decomposing an actual permutation into an outer-slot swap and an inner
permutation proves the normalized star formula. No projector law is assumed. -/
theorem average_eq_starAverage {ι : Type*} [Fintype ι]
    (T : SlotArray (Option ι))
    (h : ∀ (π : Perm ι) u, T (u ∘ optionCongr π) = T u) :
    average T = starAverage T := by
  classical
  have hc : Fintype.card (Perm (Option ι)) =
      Fintype.card (Option ι) * Fintype.card (Perm ι) := by
    simpa only [Fintype.card_prod] using
      Fintype.card_congr (Perm.decomposeOption : Perm (Option ι) ≃ Option ι × Perm ι)
  have hs (u : Option ι → SpinIndex) :
      (∑ σ : Perm (Option ι), T (u ∘ σ)) =
        (Fintype.card (Perm ι) : ℂ) * ∑ k : Option ι, T (u ∘ swap none k) := by
    calc
      _ = ∑ q : Option ι × Perm ι, T (u ∘ Perm.decomposeOption.symm q) := by
        symm
        exact Fintype.sum_bijective Perm.decomposeOption.symm
          Perm.decomposeOption.symm.bijective _ _ (fun _ => rfl)
      _ = ∑ k : Option ι, ∑ π : Perm ι, T (u ∘ swap none k) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro π _
        change T ((u ∘ swap none k) ∘ optionCongr π) = _
        exact h π _
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
  funext u
  have ha : average T u = (Fintype.card (Perm (Option ι)) : ℂ)⁻¹ *
      ∑ σ : Perm (Option ι), T (u ∘ σ) := by
    unfold average
    congr 1
    · simp only [Fintype.card_perm]
    · apply Finset.sum_congr (by ext; simp)
      intro σ _
      rfl
  rw [ha, hc, Nat.cast_mul, hs]
  unfold starAverage
  have hp : (Fintype.card (Perm ι) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card (Option ι) : ℂ)⁻¹ *
        ((Fintype.card (Perm ι) : ℂ)⁻¹ * (Fintype.card (Perm ι) : ℂ)) *
        (∑ k : Option ι, T (u ∘ swap none k)) := by rw [mul_inv_rev]; ring
    _ = _ := by rw [inv_mul_cancel₀ hp, mul_one]

def innerExchange {ι : Type*} [Fintype ι] (T : SlotArray (Option ι)) : SlotArray (Option ι) := by
  classical
  exact fun u => (Fintype.card ι : ℂ)⁻¹ *
    ∑ k : ι, T (u ∘ swap none (some k))

/-- The averaged outer/inner exchange is ((n+1)P-1)/n on the actual inner
symmetric arrays, with the original full-symmetrization normalization. -/
theorem innerExchange_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (T : SlotArray (Option ι))
    (h : ∀ (π : Perm ι) u, T (u ∘ optionCongr π) = T u)
    (u : Option ι → SpinIndex) :
    innerExchange T u =
      ((Fintype.card (Option ι) : ℂ) * average T u - T u) / (Fintype.card ι : ℂ) := by
  classical
  have hc : (Fintype.card (Option ι) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : (Fintype.card (Option ι) : ℂ) * average T u =
      T u + ∑ k : ι, T (u ∘ swap none (some k)) := by
    rw [average_eq_starAverage T h]
    unfold starAverage
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, Fintype.sum_option]
    simp
  rw [he, add_sub_cancel_left]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

/-- This array is the full ordered-slot readout of the ORIGINAL tensor
A* tensor Sym^n A*. The first factor has exactly one covariant spin slot. -/
def outerArray (n : ℕ) (D : MixedInput ℂ 1 n) : SlotArray (Option (Fin n)) := fun u =>
  mixedComponent ℂ 1 n (onesCount (fun _ : Fin 1 => u none)) (onesCount (u ∘ some)) D

theorem outerArray_fullTensor (n : ℕ) (D : MixedInput ℂ 1 n)
    (u : Option (Fin n) → SpinIndex) :
    outerArray n D u = FullTensorHermitianNorm.fullTensor 1 n D
      ((fun _ : Fin 1 => u none), u ∘ some) := rfl

theorem outerArray_inner_invariant (n : ℕ) (D : MixedInput ℂ 1 n)
    (π : Perm (Fin n)) (u : Option (Fin n) → SpinIndex) :
    outerArray n D (u ∘ optionCongr π) = outerArray n D u := by
  change mixedComponent ℂ 1 n (onesCount (fun _ : Fin 1 => u none))
    (onesCount ((u ∘ some) ∘ π)) D = _
  rw [onesCount_comp]
  rfl

theorem outerArray_average_eq_star (n : ℕ) (D : MixedInput ℂ 1 n) :
    average (outerArray n D) = starAverage (outerArray n D) :=
  average_eq_starAverage _ (outerArray_inner_invariant n D)

theorem outerArray_exchange_eq (n : ℕ) (hn : 0 < n) (D : MixedInput ℂ 1 n)
    (u : Option (Fin n) → SpinIndex) :
    innerExchange (outerArray n D) u =
      (((n + 1 : ℕ) : ℂ) * average (outerArray n D) u - outerArray n D u) / (n : ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_option, Fintype.card_fin] using
    innerExchange_eq (outerArray n D) (outerArray_inner_invariant n D) u

/-- The one-factor operator is the corresponding factor of the already
accepted two-factor factorial average used for the original free projection. -/
theorem nested_average_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : NestedFreeProjection.BiArray ι κ) (u : ι → SpinIndex) (p : κ → SpinIndex) :
    NestedFreeProjection.average T u p =
      average (fun v => average (T v) p) u := by
  classical
  simp only [NestedFreeProjection.average, average, ← Finset.mul_sum]
  ring

end ProjectiveTwistorEinsteinGerms.OuterSpinSymmetrization
end
