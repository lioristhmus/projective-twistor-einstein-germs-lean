module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerSpectralComponents
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorUpperIsometry
public import ProjectiveTwistorEinsteinGerms.Spinor.BiOneSidedPrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OneSidedTensorAverage

open FixedTangent Spinor Equiv NestedFreeProjection TwoSpinExchangeCompression
open ActualSpencerSpectralComponents TensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open AveragedTensorDiagonal BiOneSidedPrefix
open scoped BigOperators

def prefixEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun z := z.elim 0 Fin.succ
  invFun := Fin.cases none some
  left_inv z := by cases z <;> rfl
  right_inv z := Fin.cases rfl (fun _ => rfl) z

theorem cons_recover (n : ℕ) (u : Option (Fin n) → SpinIndex) :
    (Fin.cons (u none) (u ∘ some)) ∘ prefixEquiv n = u := by
  funext z
  cases z <;> rfl

theorem nested_left_only {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ)
    (h : ∀ (τ : Perm κ) u p, T u (p ∘ τ) = T u p) :
    NestedFreeProjection.average T = TwoSpinProjectionAlgebra.leftUpper T := by
  have hr : TwoSpinProjectionAlgebra.rightUpper T = T := by
    funext u
    exact OuterSpinSymmetrization.average_eq_self (T u) (fun τ p => h τ u p)
  funext u p
  rw [OuterSpinSymmetrization.nested_average_eq]
  change TwoSpinProjectionAlgebra.leftUpper (TwoSpinProjectionAlgebra.rightUpper T) u p = _
  rw [hr]

theorem nested_right_only {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ)
    (h : ∀ (π : Perm ι) u p, T (u ∘ π) p = T u p) :
    NestedFreeProjection.average T = TwoSpinProjectionAlgebra.rightUpper T := by
  have hl : TwoSpinProjectionAlgebra.leftUpper T = T := by
    funext p
    funext q
    exact congrFun (OuterSpinSymmetrization.average_eq_self (fun u => T u q)
      (fun π u => h π u q)) p
  funext u p
  rw [OuterSpinSymmetrization.nested_average_eq]
  change TwoSpinProjectionAlgebra.leftUpper (TwoSpinProjectionAlgebra.rightUpper T) u p = _
  rw [TwoSpinProjectionAlgebra.upper_commute, hl]

def leftSlice (n m : ℕ) (D : Index → MixedInput ℂ n m) (b : SpinIndex) :
    BiArray (Option (Fin n)) (Fin m) :=
  fun u t => tensorArray n m (D (u none, b)) (u ∘ some) t

def rightSlice (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : SpinIndex) :
    BiArray (Fin n) (Option (Fin m)) :=
  fun s p => tensorArray n m (D (a, p none)) s (p ∘ some)

theorem leftSlice_right_invariant (n m : ℕ) (D : Index → MixedInput ℂ n m) (b : SpinIndex)
    (τ : Perm (Fin m)) (u : Option (Fin n) → SpinIndex) (t : Fin m → SpinIndex) :
    leftSlice n m D b u (t ∘ τ) = leftSlice n m D b u t := by
  change mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (t ∘ τ)) (D (u none, b)) = _
  rw [onesCount_comp]
  rfl

theorem rightSlice_left_invariant (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : SpinIndex)
    (π : Perm (Fin n)) (s : Fin n → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    rightSlice n m D a (s ∘ π) p = rightSlice n m D a s p := by
  change mixedComponent ℂ n m (onesCount (s ∘ π)) (onesCount (p ∘ some)) (D (a, p none)) = _
  rw [onesCount_comp]
  rfl

/-- Original full output factorial mean after adding the distinguished
left slot, followed by the actual normalized left slot selection. -/
def leftInput (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : Index) : MixedInput ℂ n m :=
  TensorUpperIsometry.leftUpper n m
    (averagedTensor (n + 1) m (leftPrefix n m (fun c => tensorArray n m (D (c, a.2))))) a.1

def rightInput (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : Index) : MixedInput ℂ n m :=
  TensorUpperIsometry.rightUpper n m
    (averagedTensor n (m + 1) (rightPrefix n m (fun c => tensorArray n m (D (a.1, c))))) a.2

theorem originalArray_leftInput (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    originalArray n m (leftInput n m D) =
      TwoSpinProjectionAlgebra.leftUpper (originalArray n m D) := by
  funext u p
  change tensorArray n m (leftInput n m D (u none, p none)) (u ∘ some) (p ∘ some) = _
  rw [leftInput, TensorUpperIsometry.leftUpper_components, averagedTensor_components]
  have ht : leftPrefix n m (fun c => tensorArray n m (D (c, p none))) =
      transport (prefixEquiv n).symm (Equiv.refl (Fin m)) (leftSlice n m D (p none)) := by
    funext s t
    rfl
  rw [ht, average_transport]
  change NestedFreeProjection.average (leftSlice n m D (p none))
    ((Fin.cons (u none) (u ∘ some)) ∘ prefixEquiv n) (p ∘ some) = _
  rw [cons_recover]
  exact congrFun (congrFun (nested_left_only _ (leftSlice_right_invariant n m D (p none))) u) (p ∘ some)

theorem originalArray_rightInput (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    originalArray n m (rightInput n m D) =
      TwoSpinProjectionAlgebra.rightUpper (originalArray n m D) := by
  funext u p
  change tensorArray n m (rightInput n m D (u none, p none)) (u ∘ some) (p ∘ some) = _
  rw [rightInput, TensorUpperIsometry.rightUpper_components, averagedTensor_components]
  have ht : rightPrefix n m (fun c => tensorArray n m (D (u none, c))) =
      transport (Equiv.refl (Fin n)) (prefixEquiv m).symm (rightSlice n m D (u none)) := by
    funext s t
    rfl
  rw [ht, average_transport]
  change NestedFreeProjection.average (rightSlice n m D (u none)) (u ∘ some)
    ((Fin.cons (p none) (p ∘ some)) ∘ prefixEquiv m) = _
  rw [cons_recover]
  exact congrFun (congrFun (nested_right_only _ (rightSlice_left_invariant n m D (u none))) (u ∘ some)) p

theorem joint_leftInput (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : Index) :
    jointDiagonal n m (leftInput n m D a) =
      leftNormalized (n + 1) [a.1]
        (∑ c : SpinIndex, MvPolynomial.C (MvPolynomial.X c) * jointDiagonal n m (D (c, a.2))) := by
  rw [leftInput, TensorUpperIsometry.joint_leftUpper, joint_averagedTensor, arrayDiagonal_leftPrefix]
  simp only [arrayDiagonal_actual]

theorem joint_rightInput (n m : ℕ) (D : Index → MixedInput ℂ n m) (a : Index) :
    jointDiagonal n m (rightInput n m D a) =
      rightNormalized (m + 1) [a.2]
        (∑ c : SpinIndex, MvPolynomial.X c * jointDiagonal n m (D (a.1, c))) := by
  rw [rightInput, TensorUpperIsometry.joint_rightUpper, joint_averagedTensor, arrayDiagonal_rightPrefix]
  simp only [arrayDiagonal_actual]

end ProjectiveTwistorEinsteinGerms.OneSidedTensorAverage
end
