module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinProjectionAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerSpectralComponents

open FixedTangent Spinor Equiv FullTensorHermitianNorm
open OuterSpinSymmetrization TwoSpinExchangeCompression TwoSpinProjectionAlgebra
open ActualSpencerFullTensor ActualSpencerCompression ActualSpencerLaplacian

def OldInvariant (n m : ℕ) (T : SpinArray n m) : Prop :=
  (∀ (π : Perm (Fin n)) u p, T (u ∘ optionCongr π) p = T u p) ∧
  (∀ (τ : Perm (Fin m)) u p, T u (p ∘ optionCongr τ) = T u p)

theorem leftUpper_oldInvariant (n m : ℕ) (T : SpinArray n m) (h : OldInvariant n m T) :
    OldInvariant n m (leftUpper T) := by
  constructor
  · intro π u p
    exact average_invariant (fun v => T v p) (optionCongr π) u
  · intro τ u p
    have he : (fun v => T v (p ∘ optionCongr τ)) = (fun v => T v p) :=
      funext (fun v => h.2 τ v p)
    exact congrArg (fun S : SlotArray (Option (Fin n)) => average S u) he

theorem rightUpper_oldInvariant (n m : ℕ) (T : SpinArray n m) (h : OldInvariant n m T) :
    OldInvariant n m (rightUpper T) := by
  constructor
  · intro π u p
    have he : (fun q => T (u ∘ optionCongr π) q) = (fun q => T u q) :=
      funext (fun q => h.1 π u q)
    exact congrArg (fun S : SlotArray (Option (Fin m)) => average S p) he
  · intro τ u p
    exact average_invariant (T u) (optionCongr τ) p

theorem oldInvariant_sub (n m : ℕ) (T S : SpinArray n m)
    (hT : OldInvariant n m T) (hS : OldInvariant n m S) : OldInvariant n m (T - S) := by
  constructor
  · intro π u p
    simp only [Pi.sub_apply, hT.1, hS.1]
  · intro τ u p
    simp only [Pi.sub_apply, hT.2, hS.2]

theorem component_oldInvariant (n m : ℕ) (l r : Bool) (T : SpinArray n m)
    (h : OldInvariant n m T) : OldInvariant n m (component l r T) := by
  have hr : OldInvariant n m
      ((if r then rightUpper else LinearMap.id - rightUpper) T) := by
    cases r
    · exact oldInvariant_sub n m T (rightUpper T) h (rightUpper_oldInvariant n m T h)
    · exact rightUpper_oldInvariant n m T h
  cases l
  · exact oldInvariant_sub n m _ _ hr (leftUpper_oldInvariant n m _ hr)
  · exact leftUpper_oldInvariant n m _ hr

theorem original_oldInvariant (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    OldInvariant n m (originalArray n m D) :=
  ⟨originalArray_left_invariant n m D, originalArray_right_invariant n m D⟩

theorem originalArray_injective (n m : ℕ) : Function.Injective (originalArray n m) := by
  intro D E h
  apply outerReadout_injective n m
  rw [← arrayReadout_original n m D, ← arrayReadout_original n m E, h]

theorem originalArray_add (n m : ℕ) (D E : Index → MixedInput ℂ n m) :
    originalArray n m (D + E) = originalArray n m D + originalArray n m E := by
  funext u p
  exact (mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (p ∘ some))).map_add
    (D (u none, p none)) (E (u none, p none))

theorem originalArray_zero (n m : ℕ) :
    originalArray n m (0 : Index → MixedInput ℂ n m) = 0 := by
  funext u p
  exact (mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (p ∘ some))).map_zero

theorem component_action {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r l' r' : Bool) (T : NestedFreeProjection.BiArray ι κ) :
    component l r (component l' r' T) =
      if l = l' ∧ r = r' then component l' r' T else 0 := by
  have hl := leftUpper_component l' r' T
  have hr := rightUpper_component l' r' T
  change (if l then leftUpper else LinearMap.id - leftUpper)
    ((if r then rightUpper else LinearMap.id - rightUpper) (component l' r' T)) = _
  cases l <;> cases r <;> cases l' <;> cases r' <;> simp [hl, hr]

/-- All four projections take values in the ORIGINAL input family, by the
proved old-slot symmetry and explicit mixed-record reconstruction. -/
def projectComponent (n m : ℕ) (l r : Bool) (D : Index → MixedInput ℂ n m) :
    Index → MixedInput ℂ n m := fromArray n m (component l r (originalArray n m D))

theorem originalArray_projectComponent (n m : ℕ) (l r : Bool)
    (D : Index → MixedInput ℂ n m) :
    originalArray n m (projectComponent n m l r D) = component l r (originalArray n m D) := by
  have h := component_oldInvariant n m l r _ (original_oldInvariant n m D)
  exact originalArray_fromArray n m _ h.1 h.2

theorem projectComponent_action (n m : ℕ) (l r l' r' : Bool)
    (D : Index → MixedInput ℂ n m) :
    projectComponent n m l r (projectComponent n m l' r' D) =
      if l = l' ∧ r = r' then projectComponent n m l' r' D else 0 := by
  apply originalArray_injective n m
  have h := component_action l r l' r' (originalArray n m D)
  by_cases hs : l = l' ∧ r = r'
  · simpa only [ite_eq_left hs, originalArray_projectComponent] using h
  · simpa only [ite_eq_right hs, originalArray_projectComponent, originalArray_zero] using h

theorem projectComponent_sum (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    projectComponent n m true true D + projectComponent n m false true D +
      projectComponent n m true false D + projectComponent n m false false D = D := by
  apply originalArray_injective n m
  simp only [originalArray_add, originalArray_projectComponent]
  exact component_sum _

theorem projectComponent_eigen (n m : ℕ) (l r : Bool)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m (projectComponent (n + 1) (m + 1) l r D) =
      (2 * (1 - exchangeScalar (n + 1) l * exchangeScalar (m + 1) r)) •
        projectComponent (n + 1) (m + 1) l r D := by
  apply originalArray_injective (n + 1) (m + 1)
  simp only [original_laplacian_matrix, originalArray_smul, originalArray_projectComponent]
  exact laplacian_component _ _ (Nat.succ_pos n) (Nat.succ_pos m) l r _

theorem eigen_pp (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m (projectComponent (n + 1) (m + 1) true true D) = 0 := by
  simpa [exchangeScalar] using projectComponent_eigen n m true true D

theorem eigen_mp (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m (projectComponent (n + 1) (m + 1) false true D) =
      (2 * (1 + ((n + 1 : ℕ) : ℂ)⁻¹)) • projectComponent (n + 1) (m + 1) false true D := by
  simpa [exchangeScalar] using projectComponent_eigen n m false true D

theorem eigen_pm (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m (projectComponent (n + 1) (m + 1) true false D) =
      (2 * (1 + ((m + 1 : ℕ) : ℂ)⁻¹)) • projectComponent (n + 1) (m + 1) true false D := by
  simpa [exchangeScalar] using projectComponent_eigen n m true false D

theorem eigen_mm (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m (projectComponent (n + 1) (m + 1) false false D) =
      (2 * (1 - ((n + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)⁻¹)) •
        projectComponent (n + 1) (m + 1) false false D := by
  simpa [exchangeScalar] using projectComponent_eigen n m false false D

end ProjectiveTwistorEinsteinGerms.ActualSpencerSpectralComponents

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerComplementaryInverse

open FixedTangent Spinor TwoSpinExchangeCompression ActualSpencerSpectralComponents

/-- Precisely the source's three rational coefficients, with original-input
projectors. Here the two symmetric-factor degrees are n+1 and m+1. -/
def MInput (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) •
      projectComponent (n + 1) (m + 1) false true D +
    (((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) •
      projectComponent (n + 1) (m + 1) true false D +
    ((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
      (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) •
      projectComponent (n + 1) (m + 1) false false D

end ProjectiveTwistorEinsteinGerms.ActualSpencerComplementaryInverse
end
