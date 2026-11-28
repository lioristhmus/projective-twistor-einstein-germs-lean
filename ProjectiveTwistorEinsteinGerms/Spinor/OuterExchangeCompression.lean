module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorSymmetrization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OuterExchangeCompression

open FixedTangent Spinor Equiv OuterSpinSymmetrization
open scoped BigOperators

def orbitMean {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (i : ι) : ℂ :=
  (Fintype.card (Perm ι) : ℂ)⁻¹ * ∑ π : Perm ι, f (π i)

theorem orbitMean_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (i j : ι) : orbitMean f i = orbitMean f j := by
  unfold orbitMean
  congr 1
  apply Fintype.sum_bijective (fun π : Perm ι => π * swap i j)
    ⟨fun _ _ h => mul_right_cancel h,
      fun σ => ⟨σ * swap i j, by simp [mul_assoc]⟩⟩
  intro π
  simp

theorem orbitMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : ι → ℂ) (i : ι) : orbitMean f i = (Fintype.card ι : ℂ)⁻¹ * ∑ j : ι, f j := by
  have hp : (Fintype.card (Perm ι) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc (j : ι) : orbitMean f j = orbitMean f i := orbitMean_independent f j i
  have hs : (Fintype.card ι : ℂ) * orbitMean f i = ∑ j : ι, f j := by
    calc
      _ = ∑ j : ι, orbitMean f j := by
        simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card (Perm ι) : ℂ)⁻¹ * ∑ π : Perm ι, ∑ j : ι, f (π j) := by
        simp only [orbitMean, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = (Fintype.card (Perm ι) : ℂ)⁻¹ *
          ((Fintype.card (Perm ι) : ℂ) * ∑ j : ι, f j) := by
        simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  calc
    _ = (Fintype.card ι : ℂ)⁻¹ * ((Fintype.card ι : ℂ) * orbitMean f i) := by
      rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    _ = _ := by rw [hs]

theorem option_swap_conjugate {ι : Type*} [DecidableEq ι] (π : Perm ι) (i : ι) :
    optionCongr π * swap none (some i) = swap none (some (π i)) * optionCongr π := by
  ext z
  cases z with
  | none => simp
  | some k =>
    by_cases h : k = i
    · subst k
      simp
    · have hp : π k ≠ π i := π.injective.ne h
      simp [swap_apply_def, h, hp]

/-- Average only the old symmetric slots, with the outer spin slot fixed. -/
def innerAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : SlotArray (Option ι)) : SlotArray (Option ι) := fun u =>
  (Fintype.card (Perm ι) : ℂ)⁻¹ * ∑ π : Perm ι, T (u ∘ optionCongr π)

theorem innerAverage_eq_original {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : SlotArray (Option ι)) (u : Option ι → SpinIndex) :
    innerAverage T u = average (fun v => T (fun z : Option ι => z.elim (u none) v))
      (u ∘ some) := by
  classical
  unfold innerAverage average
  congr 1
  · simp only [Fintype.card_perm]
  · apply Finset.sum_congr (by ext; simp)
    intro π _
    apply congrArg T
    funext z
    cases z <;> rfl

/-- Compression of ONE specified outer/inner exchange by the original
inner averaging projection, restricted to the original inner symmetric space. -/
def compressedExchange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (T : SlotArray (Option ι)) : SlotArray (Option ι) :=
  innerAverage (fun u => T (u ∘ swap none (some i)))

theorem compressedExchange_eq_orbitMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (T : SlotArray (Option ι))
    (h : ∀ (π : Perm ι) u, T (u ∘ optionCongr π) = T u)
    (u : Option ι → SpinIndex) :
    compressedExchange i T u = orbitMean (fun k => T (u ∘ swap none (some k))) i := by
  unfold compressedExchange innerAverage orbitMean
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  change T (u ∘ (optionCongr π * swap none (some i))) = _
  rw [option_swap_conjugate]
  change T ((u ∘ swap none (some (π i))) ∘ optionCongr π) = _
  exact h π _

theorem compressedExchange_eq_innerExchange {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (i : ι) (T : SlotArray (Option ι))
    (h : ∀ (π : Perm ι) u, T (u ∘ optionCongr π) = T u) :
    compressedExchange i T = innerExchange T := by
  funext u
  rw [compressedExchange_eq_orbitMean i T h, orbitMean_eq]
  unfold innerExchange
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg T
  funext z
  apply congrArg u
  by_cases hz : z = none <;> by_cases hk : z = some k <;>
    simp [swap_apply_def, hz, hk]

/-- The source's C_n is the compression of every fixed exchange, not an
operator introduced by assuming the spectral formula. This statement uses the
ORIGINAL tensor-product input and its full ordered-slot readout. -/
theorem actual_fixed_compression_eq (n : ℕ) (hn : 0 < n) (D : MixedInput ℂ 1 n)
    (i : Fin n) (u : Option (Fin n) → SpinIndex) :
    compressedExchange i (outerArray n D) u =
      (((n + 1 : ℕ) : ℂ) * average (outerArray n D) u - outerArray n D u) / (n : ℂ) := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [compressedExchange_eq_innerExchange i _ (outerArray_inner_invariant n D)]
  exact outerArray_exchange_eq n hn D u

end ProjectiveTwistorEinsteinGerms.OuterExchangeCompression
end
