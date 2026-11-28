module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualTensorSlotDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorDiagonalRecovery

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal
open scoped BigOperators

theorem full_word_rank (n : ℕ) (s : Fin n → SpinIndex) :
    remainingSlots n (List.ofFn s) = 0 := by
  rw [remainingSlots_eq_sub, List.length_ofFn, Nat.sub_self]

/-- Reading ALL slots in their original order recovers the original
component, with no binomial/factorial rescaling of that component. -/
theorem component_recovery (n : ℕ) (T : Components n) (hT : CountSymmetric n T)
    (s : Fin n → SpinIndex) :
    constantCoeff (normalized n (List.ofFn s) (diagonal n T)) = T s := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    simp [normalized, wordDerivative, diagonal]
    exact congrArg T (Subsingleton.elim _ _)
  | succ n ih =>
    rw [List.ofFn_succ, normalized_cons_diagonal n T hT (s 0)]
    calc
      _ = T (Fin.cons (s 0) (fun i => s i.succ)) :=
        ih _ (countSymmetric_slice T hT (s 0)) (fun i => s i.succ)
      _ = T s := congrArg T (by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i)

theorem diagonal_ext (n : ℕ) (T S : Components n)
    (hT : CountSymmetric n T) (hS : CountSymmetric n S) (h : diagonal n T = diagonal n S) : T = S := by
  funext s
  calc
    T s = constantCoeff (normalized n (List.ofFn s) (diagonal n T)) := (component_recovery n T hT s).symm
    _ = constantCoeff (normalized n (List.ofFn s) (diagonal n S)) :=
      congrArg (fun P : Poly => constantCoeff (normalized n (List.ofFn s) P)) h
    _ = S s := component_recovery n S hS s

theorem actual_component_recovery (n : ℕ) (ψ : symmetricForms ℂ n) (s : Fin n → SpinIndex) :
    constantCoeff (normalized n (List.ofFn s) (diagonal n (components n ψ))) =
      ψ.val (fun i => basisVector ℂ (s i)) :=
  component_recovery n _ (components_countSymmetric n ψ) s

/-- Polynomial equality determines the ORIGINAL symmetric multilinear
form in every rank, including degree zero. -/
theorem actual_diagonal_injective (n : ℕ) :
    Function.Injective (fun ψ : symmetricForms ℂ n => diagonal n (components n ψ)) := by
  intro ψ φ h
  have hc := diagonal_ext n _ _ (components_countSymmetric n ψ) (components_countSymmetric n φ) h
  apply (recordLinearEquiv ℂ n).injective
  funext k
  exact congrArg (fun T : Components n => T (canonicalSlots k)) hc

theorem mixed_left_component_recovery (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    constantCoeff (normalized n (List.ofFn s) (diagonal n (leftComponents n m U t))) =
      mixedComponent ℂ n m (onesCount s) (onesCount t) U :=
  component_recovery n _ (left_countSymmetric n m U t) s

theorem mixed_right_component_recovery (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    constantCoeff (normalized m (List.ofFn t) (diagonal m (rightComponents n m U s))) =
      mixedComponent ℂ n m (onesCount s) (onesCount t) U :=
  component_recovery m _ (right_countSymmetric n m U s) t

theorem mixed_left_diagonal_ext (n m : ℕ) (U V : MixedInput ℂ n m)
    (h : ∀ t : Fin m → SpinIndex, diagonal n (leftComponents n m U t) =
      diagonal n (leftComponents n m V t)) : U = V := by
  apply mixedComponent_ext
  intro a b
  have hc := diagonal_ext n _ _ (left_countSymmetric n m U (canonicalSlots b))
    (left_countSymmetric n m V (canonicalSlots b)) (h (canonicalSlots b))
  have ha := congrArg (fun T : Components n => T (canonicalSlots a)) hc
  simpa only [leftComponents, onesCount_canonicalSlots] using ha

theorem mixed_right_diagonal_ext (n m : ℕ) (U V : MixedInput ℂ n m)
    (h : ∀ s : Fin n → SpinIndex, diagonal m (rightComponents n m U s) =
      diagonal m (rightComponents n m V s)) : U = V := by
  apply mixedComponent_ext
  intro a b
  have hc := diagonal_ext m _ _ (right_countSymmetric n m U (canonicalSlots a))
    (right_countSymmetric n m V (canonicalSlots a)) (h (canonicalSlots a))
  have hb := congrArg (fun T : Components m => T (canonicalSlots b)) hc
  simpa only [rightComponents, onesCount_canonicalSlots] using hb

end ProjectiveTwistorEinsteinGerms.TensorDiagonalRecovery
end
