module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerLaplacian
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TwoSpinProjectionAlgebra

open FixedTangent Spinor Equiv NestedFreeProjection
open TwoSpinExchangeCompression ActualSpencerLaplacian
open scoped BigOperators

def leftUpper {ι κ : Type*} [Fintype ι] : BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun T u p := OuterSpinSymmetrization.average (fun v => T v p) u
  map_add' T S := by
    classical
    funext u p
    simp only [OuterSpinSymmetrization.average, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    classical
    funext u p
    simp only [OuterSpinSymmetrization.average, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

def rightUpper {ι κ : Type*} [Fintype κ] : BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun T u p := OuterSpinSymmetrization.average (T u) p
  map_add' T S := by
    classical
    funext u p
    simp only [OuterSpinSymmetrization.average, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    classical
    funext u p
    simp only [OuterSpinSymmetrization.average, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

theorem leftUpper_idempotent {ι κ : Type*} [Fintype ι] (T : BiArray ι κ) :
    leftUpper (leftUpper T) = leftUpper T := by
  funext u p
  exact congrFun (OuterSpinSymmetrization.average_idempotent (fun v => T v p)) u

theorem rightUpper_idempotent {ι κ : Type*} [Fintype κ] (T : BiArray ι κ) :
    rightUpper (rightUpper T) = rightUpper T := by
  funext u p
  exact congrFun (OuterSpinSymmetrization.average_idempotent (T u)) p

theorem upper_commute {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ) :
    leftUpper (rightUpper T) = rightUpper (leftUpper T) := by
  classical
  funext u p
  change OuterSpinSymmetrization.average
    (fun v => OuterSpinSymmetrization.average (T v) p) u =
    OuterSpinSymmetrization.average (fun q => OuterSpinSymmetrization.average (fun v => T v q) u) p
  simp only [OuterSpinSymmetrization.average, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- true is the upper averaging projection, false its actual complement. -/
def component {ι κ : Type*} [Fintype ι] [Fintype κ] (upLeft upRight : Bool) :
    BiArray ι κ →ₗ[ℂ] BiArray ι κ :=
  (if upLeft then leftUpper else LinearMap.id - leftUpper).comp
    (if upRight then rightUpper else LinearMap.id - rightUpper)

theorem leftUpper_component {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : Bool) (T : BiArray ι κ) :
    leftUpper (component l r T) = if l then component l r T else 0 := by
  cases l <;> simp [component, map_sub, leftUpper_idempotent]

theorem rightUpper_component {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : Bool) (T : BiArray ι κ) :
    rightUpper (component l r T) = if r then component l r T else 0 := by
  have hc (S : BiArray ι κ) : rightUpper (leftUpper S) = leftUpper (rightUpper S) :=
    (upper_commute S).symm
  cases l <;> cases r <;> simp [component, map_sub, hc, rightUpper_idempotent]

theorem component_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ) :
    component true true T + component false true T +
      component true false T + component false false T = T := by
  change leftUpper (rightUpper T) + (rightUpper T - leftUpper (rightUpper T)) +
    leftUpper (T - rightUpper T) + ((T - rightUpper T) - leftUpper (T - rightUpper T)) = T
  module

abbrev SpinArray (n m : ℕ) := BiArray (Option (Fin n)) (Option (Fin m))

def leftC (n m : ℕ) : SpinArray n m →ₗ[ℂ] SpinArray n m :=
  (n : ℂ)⁻¹ • (((n : ℂ) + 1) • leftUpper - LinearMap.id)

def rightC (n m : ℕ) : SpinArray n m →ₗ[ℂ] SpinArray n m :=
  (m : ℂ)⁻¹ • (((m : ℂ) + 1) • rightUpper - LinearMap.id)

def exchangeScalar (n : ℕ) (up : Bool) : ℂ := if up then 1 else -(n : ℂ)⁻¹

theorem leftC_component (n m : ℕ) (hn : 0 < n) (l r : Bool) (T : SpinArray n m) :
    leftC n m (component l r T) = exchangeScalar n l • component l r T := by
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  change (n : ℂ)⁻¹ • (((n : ℂ) + 1) • leftUpper (component l r T) - component l r T) = _
  rw [leftUpper_component]
  cases l with
  | false =>
    simp only [exchangeScalar, Bool.false_eq_true, ite_false]
    module
  | true =>
    simp only [exchangeScalar, ite_true]
    match_scalars
    field_simp [hc]
    ring

theorem rightC_component (n m : ℕ) (hm : 0 < m) (l r : Bool) (T : SpinArray n m) :
    rightC n m (component l r T) = exchangeScalar m r • component l r T := by
  have hc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  change (m : ℂ)⁻¹ • (((m : ℂ) + 1) • rightUpper (component l r T) - component l r T) = _
  rw [rightUpper_component]
  cases r with
  | false =>
    simp only [exchangeScalar, Bool.false_eq_true, ite_false]
    module
  | true =>
    simp only [exchangeScalar, ite_true]
    match_scalars
    field_simp [hc]
    ring

def laplacianMatrix (n m : ℕ) : SpinArray n m →ₗ[ℂ] SpinArray n m :=
  (2 : ℂ) • (LinearMap.id - (leftC n m).comp (rightC n m))

theorem laplacian_component (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (l r : Bool) (T : SpinArray n m) :
    laplacianMatrix n m (component l r T) =
      (2 * (1 - exchangeScalar n l * exchangeScalar m r)) • component l r T := by
  change (2 : ℂ) • (component l r T - leftC n m (rightC n m (component l r T))) = _
  rw [rightC_component n m hm, map_smul, leftC_component n m hn]
  module

theorem leftExchange_eq_leftC (n m : ℕ) (hn : 0 < n) (T : SpinArray n m)
    (h : ∀ (π : Perm (Fin n)) u p, T (u ∘ optionCongr π) p = T u p) :
    leftExchange T = leftC n m T := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  funext u p
  change OuterSpinSymmetrization.innerExchange (fun v => T v p) u =
    (n : ℂ)⁻¹ * (((n : ℂ) + 1) * OuterSpinSymmetrization.average (fun v => T v p) u - T u p)
  rw [OuterSpinSymmetrization.innerExchange_eq (fun v => T v p) (fun π v => h π v p)]
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

theorem rightExchange_eq_rightC (n m : ℕ) (hm : 0 < m) (T : SpinArray n m)
    (h : ∀ (τ : Perm (Fin m)) u p, T u (p ∘ optionCongr τ) = T u p) :
    rightExchange T = rightC n m T := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  funext u p
  change OuterSpinSymmetrization.innerExchange (T u) p =
    (m : ℂ)⁻¹ * (((m : ℂ) + 1) * OuterSpinSymmetrization.average (T u) p - T u p)
  rw [OuterSpinSymmetrization.innerExchange_eq (T u) (fun τ v => h τ u v)]
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

theorem originalArray_sub (n m : ℕ) (D E : Index → MixedInput ℂ n m) :
    originalArray n m (D - E) = originalArray n m D - originalArray n m E := by
  funext u p
  exact (mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (p ∘ some))).map_sub
    (D (u none, p none)) (E (u none, p none))

theorem originalArray_smul (n m : ℕ) (c : ℂ) (D : Index → MixedInput ℂ n m) :
    originalArray n m (c • D) = c • originalArray n m D := by
  funext u p
  exact (mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (p ∘ some))).map_smul
    c (D (u none, p none))

theorem originalArray_compressedInput (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    originalArray (n + 1) (m + 1) (compressedPairInput n m D) =
      leftExchange (rightExchange (originalArray (n + 1) (m + 1) D)) := by
  unfold compressedPairInput
  rw [originalArray_fromArray _ _ _
    (pairCompression_left_invariant _ _ _) (pairCompression_right_invariant _ _ _)]
  exact original_pair_compression_eq _ _ _ _ _

/-- The computed four-component matrix is the actual original-input Spencer
Laplacian already identified by all Hermitian pairings and uniqueness. -/
theorem original_laplacian_matrix (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    originalArray (n + 1) (m + 1) (spencerLaplacian n m D) =
      laplacianMatrix (n + 1) (m + 1) (originalArray (n + 1) (m + 1) D) := by
  unfold spencerLaplacian
  rw [originalArray_smul, originalArray_sub, originalArray_compressedInput]
  rw [leftExchange_eq_leftC _ _ (Nat.succ_pos n) _
    (rightExchange_left_invariant _ (originalArray_left_invariant _ _ D))]
  rw [rightExchange_eq_rightC _ _ (Nat.succ_pos m) _ (originalArray_right_invariant _ _ D)]
  rfl

end ProjectiveTwistorEinsteinGerms.TwoSpinProjectionAlgebra
end
