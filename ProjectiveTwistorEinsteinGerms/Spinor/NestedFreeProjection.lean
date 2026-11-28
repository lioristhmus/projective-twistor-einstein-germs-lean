module

public import ProjectiveTwistorEinsteinGerms.Spinor.HighestProjection
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NestedFreeProjection

open FixedTangent Spinor Equiv
open scoped BigOperators

abbrev BiArray (ι κ : Type*) := (ι → SpinIndex) → (κ → SpinIndex) → ℂ

def reindex {ι κ : Type*} (π : Perm ι) (τ : Perm κ) (T : BiArray ι κ) : BiArray ι κ :=
  fun u p => T (u ∘ π) (p ∘ τ)

def average {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ) : BiArray ι κ := by
  classical
  exact fun u p => ((Fintype.card (Perm ι) : ℂ) * (Fintype.card (Perm κ) : ℂ))⁻¹ *
    ∑ π : Perm ι, ∑ τ : Perm κ, T (u ∘ π) (p ∘ τ)

theorem average_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray ι κ) (π : Perm ι) (τ : Perm κ) :
    average (reindex π τ T) = average T := by
  classical
  funext u p
  unfold average reindex
  congr 1
  exact Fintype.sum_bijective (fun σ : Perm ι => σ * π)
    ⟨fun _ _ h => mul_right_cancel h, fun σ => ⟨σ * π⁻¹, by simp [mul_assoc]⟩⟩ _ _
    (fun _ => Fintype.sum_bijective (fun υ : Perm κ => υ * τ)
      ⟨fun _ _ h => mul_right_cancel h, fun υ => ⟨υ * τ⁻¹, by simp [mul_assoc]⟩⟩ _ _
      (fun _ => rfl))

theorem average_add {ι κ : Type*} [Fintype ι] [Fintype κ] (T S : BiArray ι κ) :
    average (T + S) = average T + average S := by
  classical
  funext u p
  simp only [average, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem average_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (T : BiArray ι κ) :
    average (c • T) = c • average T := by
  classical
  funext u p
  simp only [average, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

def averageLinear {ι κ : Type*} [Fintype ι] [Fintype κ] :
    BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun := average
  map_add' := average_add
  map_smul' := average_smul

def finiteReindexAverage {ι κ α β : Type*} [Fintype α] [Fintype β]
    (π : α → Perm ι) (τ : β → Perm κ) (T : BiArray ι κ) : BiArray ι κ :=
  ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ •
    ∑ a : α, ∑ b : β, reindex (π a) (τ b) T

theorem average_absorbs_finite_reindex {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (π : α → Perm ι) (τ : β → Perm κ) (T : BiArray ι κ) :
    average (finiteReindexAverage π τ T) = average T := by
  classical
  change averageLinear (finiteReindexAverage π τ T) = average T
  unfold finiteReindexAverage
  rw [map_smul, map_sum]
  simp only [map_sum]
  have h (a : α) (b : β) : averageLinear (reindex (π a) (τ b) T) = average T :=
    average_reindex T (π a) (τ b)
  simp only [h]
  funext u p
  simp only [Pi.smul_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  have hn : (Fintype.card α : ℂ) * (Fintype.card β : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc
    _ = (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ *
      ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))) * average T u p := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]

/-- Average the old slots while fixing the newly exposed pair. -/
def prefixInnerAverage {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) := by
  classical
  exact finiteReindexAverage (fun π : Perm ι => Equiv.optionCongr π)
    (fun τ : Perm κ => Equiv.optionCongr τ) T

theorem prefixInnerAverage_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray (Option ι) (Option κ)) (u : Option ι → SpinIndex) (p : Option κ → SpinIndex) :
    prefixInnerAverage T u p =
      average (fun v w => T (fun z : Option ι => z.elim (u none) v)
        (fun z : Option κ => z.elim (p none) w))
        (u ∘ some) (p ∘ some) := by
  classical
  unfold prefixInnerAverage finiteReindexAverage average
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _hπ
  apply Finset.sum_congr rfl
  intro τ _hτ
  have hu : u ∘ Equiv.optionCongr π =
      (fun z : Option ι => z.elim (u none) ((u ∘ some) ∘ π)) := by
    funext z
    cases z <;> rfl
  have hp : p ∘ Equiv.optionCongr τ =
      (fun z : Option κ => z.elim (p none) ((p ∘ some) ∘ τ)) := by
    funext z
    cases z <;> rfl
  exact congrArg₂ T hu hp

theorem average_absorbs_prefix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray (Option ι) (Option κ)) : average (prefixInnerAverage T) = average T := by
  classical
  exact average_absorbs_finite_reindex (fun π : Perm ι => Equiv.optionCongr π)
    (fun τ : Perm κ => Equiv.optionCongr τ) T

/-- The existing factorial-normalized source projection is exactly this
average. In particular no alternative normalization has been introduced. -/
theorem average_eq_original (r : ℕ) (T : HighestSpinor.Array r) :
    average T = HighestSpinor.average T := by
  classical
  funext u p
  simp only [average, HighestSpinor.average, Fintype.card_perm, HighestSpinor.Slots,
    Fintype.card_sum, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro π _hπ
  apply Finset.sum_congr (by ext; simp)
  intro τ _hτ
  rfl

def transport {ι κ ι' κ' : Type*} (e : ι ≃ ι') (f : κ ≃ κ')
    (T : BiArray ι' κ') : BiArray ι κ := fun u p => T (u ∘ e.symm) (p ∘ f.symm)

theorem average_transport {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (e : ι ≃ ι') (f : κ ≃ κ') (T : BiArray ι' κ') :
    average (transport e f T) = transport e f (average T) := by
  classical
  have he : Fintype.card (Perm ι) = Fintype.card (Perm ι') := Fintype.card_congr e.permCongr
  have hf : Fintype.card (Perm κ) = Fintype.card (Perm κ') := Fintype.card_congr f.permCongr
  funext u p
  unfold average transport
  rw [he, hf]
  congr 1
  apply Fintype.sum_bijective e.permCongr e.permCongr.bijective _ _
  intro π
  apply Fintype.sum_bijective f.permCongr f.permCongr.bijective _ _
  intro τ
  apply congrArg₂ T
  · funext z
    simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · funext z
    simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

end ProjectiveTwistorEinsteinGerms.NestedFreeProjection
end
