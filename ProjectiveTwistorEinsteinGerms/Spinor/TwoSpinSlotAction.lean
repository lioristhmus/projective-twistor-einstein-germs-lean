module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Spinor.NestedFreeProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TwoSpinSlotAction

open FixedTangent Spinor Equiv SpinConnectionAlgebra NestedFreeProjection
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Positive covariant insertion in EVERY unprimed slot, in the original
column-input convention A(output,input). No slot multiplicity is suppressed. -/
def leftAction (A : SpinMatrix) : BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun T u p := ∑ s : ι, ∑ b : SpinIndex, A b (u s) * T (Function.update u s b) p
  map_add' T S := by
    funext u p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext u p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro b _
    ring

def rightAction (B : SpinMatrix) : BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun T u p := ∑ s : κ, ∑ b : SpinIndex, B b (p s) * T u (Function.update p s b)
  map_add' T S := by
    funext u p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext u p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro b _
    ring

def action (A B : SpinMatrix) : BiArray ι κ →ₗ[ℂ] BiArray ι κ := leftAction A + rightAction B

omit [Fintype ι] in
theorem update_comp (π : Perm ι) (u : ι → SpinIndex) (s : ι) (b : SpinIndex) :
    Function.update u (π s) b ∘ π = Function.update (u ∘ π) s b := by
  funext k
  by_cases hk : k = s
  · subst k
    simp
  · have hp : π k ≠ π s := fun h => hk (π.injective h)
    simp only [Function.comp_apply, Function.update_of_ne hp, Function.update_of_ne hk]

omit [Fintype κ] [DecidableEq κ] in
theorem left_reindex (A : SpinMatrix) (T : BiArray ι κ) (π : Perm ι) (τ : Perm κ) :
    leftAction A (reindex π τ T) = reindex π τ (leftAction A T) := by
  funext u p
  change (∑ s : ι, ∑ b : SpinIndex, A b (u s) * T (Function.update u s b ∘ π) (p ∘ τ)) =
    ∑ s : ι, ∑ b : SpinIndex, A b ((u ∘ π) s) * T (Function.update (u ∘ π) s b) (p ∘ τ)
  calc
    _ = ∑ s : ι, ∑ b : SpinIndex,
        A b (u (π s)) * T (Function.update u (π s) b ∘ π) (p ∘ τ) :=
      (Fintype.sum_bijective π π.bijective _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [update_comp, Function.comp_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem right_reindex (B : SpinMatrix) (T : BiArray ι κ) (π : Perm ι) (τ : Perm κ) :
    rightAction B (reindex π τ T) = reindex π τ (rightAction B T) := by
  funext u p
  change (∑ s : κ, ∑ b : SpinIndex, B b (p s) * T (u ∘ π) (Function.update p s b ∘ τ)) =
    ∑ s : κ, ∑ b : SpinIndex, B b ((p ∘ τ) s) * T (u ∘ π) (Function.update (p ∘ τ) s b)
  calc
    _ = ∑ s : κ, ∑ b : SpinIndex,
        B b (p (τ s)) * T (u ∘ π) (Function.update p (τ s) b ∘ τ) :=
      (Fintype.sum_bijective τ τ.bijective _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [update_comp, Function.comp_apply]

theorem action_reindex (A B : SpinMatrix) (T : BiArray ι κ) (π : Perm ι) (τ : Perm κ) :
    action A B (reindex π τ T) = reindex π τ (action A B T) := by
  change leftAction A (reindex π τ T) + rightAction B (reindex π τ T) = _
  rw [left_reindex, right_reindex]
  rfl

theorem average_as_sum (T : BiArray ι κ) :
    average T = ((Fintype.card (Perm ι) : ℂ) * (Fintype.card (Perm κ) : ℂ))⁻¹ •
      ∑ π : Perm ι, ∑ τ : Perm κ, reindex π τ T := by
  funext u p
  simp only [average, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, reindex, Fintype.card_perm]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro π _
  apply Finset.sum_congr (by ext; simp)
  intro τ _
  rfl

/-- Exact commutation with the ORIGINAL normalized average. There is no
degree multiplier, pure-tensor restriction or tracefree input assumption. -/
theorem action_average (A B : SpinMatrix) (T : BiArray ι κ) :
    action A B (average T) = average (action A B T) := by
  rw [average_as_sum T, map_smul, map_sum]
  simp only [map_sum, action_reindex]
  exact (average_as_sum (action A B T)).symm

theorem highest_average_action (A B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    action A B (HighestSpinor.average T) = HighestSpinor.average (action A B T) := by
  rw [← average_eq_original, action_average, average_eq_original]

theorem action_flip (A B : SpinMatrix) (T : BiArray ι κ) :
    action B A (fun p u => T u p) = fun p u => action A B T u p := by
  funext p u
  change (∑ s : κ, ∑ b : SpinIndex, B b (p s) * T u (Function.update p s b)) +
      (∑ s : ι, ∑ b : SpinIndex, A b (u s) * T (Function.update u s b) p) = _
  exact add_comm _ _

end ProjectiveTwistorEinsteinGerms.TwoSpinSlotAction
end
