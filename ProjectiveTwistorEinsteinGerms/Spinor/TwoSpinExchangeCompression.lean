module

public import ProjectiveTwistorEinsteinGerms.Spinor.OuterExchangeCompression
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerFullTensor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TwoSpinExchangeCompression

open FixedTangent Spinor Equiv NestedFreeProjection OuterSpinSymmetrization
open OuterExchangeCompression ActualSpencerFullTensor
open scoped BigOperators

def leftCompression {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) :=
  fun u p => compressedExchange i (fun v => T v p) u

def rightCompression {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : κ) (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) :=
  fun u p => compressedExchange j (T u) p

def leftExchange {ι κ : Type*} [Fintype ι]
    (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) :=
  fun u p => innerExchange (fun v => T v p) u

def rightExchange {ι κ : Type*} [Fintype κ]
    (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) :=
  fun u p => innerExchange (T u) p

def pairCompression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) (T : BiArray (Option ι) (Option κ)) : BiArray (Option ι) (Option κ) :=
  leftCompression i (rightCompression j T)

/-- The simultaneous fixed exchange followed by the ORIGINAL inner
factorial average in both spin factors. -/
theorem pairCompression_expansion {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ)
    (T : BiArray (Option ι) (Option κ)) (u : Option ι → SpinIndex) (p : Option κ → SpinIndex) :
    pairCompression i j T u p =
      ((Fintype.card (Perm ι) : ℂ) * (Fintype.card (Perm κ) : ℂ))⁻¹ *
        ∑ π : Perm ι, ∑ τ : Perm κ,
          T ((u ∘ optionCongr π) ∘ swap none (some i))
            ((p ∘ optionCongr τ) ∘ swap none (some j)) := by
  unfold pairCompression leftCompression rightCompression compressedExchange innerAverage
  simp only [Finset.mul_sum, mul_inv_rev]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem leftCompression_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i : ι) (T : BiArray (Option ι) (Option κ))
    (h : ∀ (π : Perm ι) u p, T (u ∘ optionCongr π) p = T u p) :
    leftCompression i T = leftExchange T := by
  funext u p
  exact congrFun (compressedExchange_eq_innerExchange i (fun v => T v p)
    (fun π v => h π v p)) u

theorem rightCompression_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (j : κ) (T : BiArray (Option ι) (Option κ))
    (h : ∀ (τ : Perm κ) u p, T u (p ∘ optionCongr τ) = T u p) :
    rightCompression j T = rightExchange T := by
  funext u p
  exact congrFun (compressedExchange_eq_innerExchange j (T u) (fun τ v => h τ u v)) p

theorem rightExchange_left_invariant {ι κ : Type*} [Fintype κ]
    (T : BiArray (Option ι) (Option κ))
    (h : ∀ (π : Perm ι) u p, T (u ∘ optionCongr π) p = T u p)
    (π : Perm ι) (u : Option ι → SpinIndex) (p : Option κ → SpinIndex) :
    rightExchange T (u ∘ optionCongr π) p = rightExchange T u p := by
  classical
  unfold rightExchange innerExchange
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact h π u _

/-- The compressed simultaneous pair exchange is C_n tensor C_m on the
original inner-symmetric space. Both factor identities were proved, not assumed. -/
theorem pairCompression_eq_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (i : ι) (j : κ) (T : BiArray (Option ι) (Option κ))
    (hl : ∀ (π : Perm ι) u p, T (u ∘ optionCongr π) p = T u p)
    (hr : ∀ (τ : Perm κ) u p, T u (p ∘ optionCongr τ) = T u p) :
    pairCompression i j T = leftExchange (rightExchange T) := by
  unfold pairCompression
  rw [rightCompression_eq j T hr]
  exact leftCompression_eq i _ (rightExchange_left_invariant T hl)

/-- Full ordered-slot readout of the ORIGINAL V* tensor MixedInput(n,m). -/
def originalArray (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    BiArray (Option (Fin n)) (Option (Fin m)) := fun u p =>
  mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount (p ∘ some)) (D (u none, p none))

theorem originalArray_outerReadout (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (u : Option (Fin n) → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    originalArray n m D u p = outerReadout n m D ((u none, p none), (u ∘ some, p ∘ some)) := rfl

theorem originalArray_left_invariant (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (π : Perm (Fin n)) (u : Option (Fin n) → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    originalArray n m D (u ∘ optionCongr π) p = originalArray n m D u p := by
  change mixedComponent ℂ n m (onesCount ((u ∘ some) ∘ π)) (onesCount (p ∘ some))
    (D (u none, p none)) = _
  rw [onesCount_comp]
  rfl

theorem originalArray_right_invariant (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (τ : Perm (Fin m)) (u : Option (Fin n) → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    originalArray n m D u (p ∘ optionCongr τ) = originalArray n m D u p := by
  change mixedComponent ℂ n m (onesCount (u ∘ some)) (onesCount ((p ∘ some) ∘ τ))
    (D (u none, p none)) = _
  rw [onesCount_comp]
  rfl

theorem original_pair_compression_eq (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (i : Fin n) (j : Fin m) :
    pairCompression i j (originalArray n m D) = leftExchange (rightExchange (originalArray n m D)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nonempty (Fin m) := ⟨j⟩
  exact pairCompression_eq_product i j _ (originalArray_left_invariant n m D)
    (originalArray_right_invariant n m D)

end ProjectiveTwistorEinsteinGerms.TwoSpinExchangeCompression
end
