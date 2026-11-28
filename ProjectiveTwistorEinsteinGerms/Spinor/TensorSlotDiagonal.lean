module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedLowerProduct
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorSlotDiagonal

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open scoped BigOperators

abbrev Components (n : ℕ) := (Fin n → SpinIndex) → ℂ

/-- Symmetry in the already proved source slot-count coordinates. Actual
symmetric multilinear forms satisfy this by component_eq_generalRecord. -/
def CountSymmetric (n : ℕ) (T : Components n) : Prop :=
  ∀ s t, onesCount s = onesCount t → T s = T t

theorem onesCount_cons_val {n : ℕ} (a : SpinIndex) (s : Fin n → SpinIndex) :
    (onesCount (Fin.cons a s)).val = a.val + (onesCount s).val := by
  simp [onesCount, Fin.sum_univ_succ]

theorem countSymmetric_slice {n : ℕ} (T : Components (n + 1))
    (hT : CountSymmetric (n + 1) T) (a : SpinIndex) :
    CountSymmetric n (fun s => T (Fin.cons a s)) := by
  intro s t h
  apply hT
  apply Fin.ext
  simp only [onesCount_cons_val, congrArg Fin.val h]

theorem countSymmetric_prefix_swap {n : ℕ} (T : Components (n + 2))
    (hT : CountSymmetric (n + 2) T) (a b : SpinIndex) (s : Fin n → SpinIndex) :
    T (Fin.cons a (Fin.cons b s)) = T (Fin.cons b (Fin.cons a s)) := by
  apply hT
  apply Fin.ext
  simp only [onesCount_cons_val]
  omega

def splitFirst (n : ℕ) : (Fin (n + 1) → SpinIndex) ≃ SpinIndex × (Fin n → SpinIndex) where
  toFun s := (s 0, fun i => s i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv s := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv z := by
    apply Prod.ext
    · rfl
    · rfl

theorem sum_assignments_cons (n : ℕ) (P : (Fin (n + 1) → SpinIndex) → Poly) :
    (∑ s, P s) = ∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, P (Fin.cons a s) := by
  calc
    _ = ∑ z : SpinIndex × (Fin n → SpinIndex), P ((splitFirst n).symm z) :=
      (Fintype.sum_bijective (splitFirst n).symm (splitFirst n).symm.bijective
        _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- The diagonal keeps EVERY ordered component and its multiplicity. -/
def diagonal : (n : ℕ) → Components n → Poly
  | 0, T => ∑ s : Fin 0 → SpinIndex, C (T s)
  | n + 1, T => ∑ a : SpinIndex, X a * diagonal n (fun s => T (Fin.cons a s))

theorem diagonal_expansion (n : ℕ) (T : Components n) :
    diagonal n T = ∑ s : Fin n → SpinIndex, C (T s) * ∏ i : Fin n, X (s i) := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [sum_assignments_cons]
    change (∑ a : SpinIndex, X a * diagonal n (fun s => T (Fin.cons a s))) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem diagonal_homogeneous (n : ℕ) (T : Components n) :
    (diagonal n T).IsHomogeneous n := by
  induction n with
  | zero =>
    apply IsHomogeneous.sum
    intro s _
    exact isHomogeneous_C _ _
  | succ n ih =>
    apply IsHomogeneous.sum
    intro a _
    simpa only [Nat.one_add] using (isHomogeneous_X ℂ a).mul (ih (fun s => T (Fin.cons a s)))

theorem pderiv_diagonal_split (n : ℕ) (T : Components (n + 1)) (a : SpinIndex) :
    pderiv a (diagonal (n + 1) T) = diagonal n (fun s => T (Fin.cons a s)) +
      ∑ b : SpinIndex, X b * pderiv a (diagonal n (fun s => T (Fin.cons b s))) := by
  change pderiv a (∑ b : SpinIndex, X b * diagonal n (fun s => T (Fin.cons b s))) = _
  fin_cases a <;> simp [Fin.sum_univ_two] <;> ring

/-- Differentiation selects one literal symmetric tensor slot, with the
exact original degree factor and no binomial rescaling of components. -/
theorem pderiv_diagonal (n : ℕ) (T : Components (n + 1))
    (hT : CountSymmetric (n + 1) T) (a : SpinIndex) :
    pderiv a (diagonal (n + 1) T) = (((n + 1 : ℕ) : ℂ)) •
      diagonal n (fun s => T (Fin.cons a s)) := by
  induction n with
  | zero =>
    rw [pderiv_diagonal_split]
    have hz : ∀ b : SpinIndex, pderiv a (diagonal 0 (fun s => T (Fin.cons b s))) = 0 := by
      intro b
      simp [diagonal]
    simp [hz]
  | succ n ih =>
    rw [pderiv_diagonal_split]
    have hp : ∀ b : SpinIndex,
        pderiv a (diagonal (n + 1) (fun s => T (Fin.cons b s))) =
          (((n + 1 : ℕ) : ℂ)) • diagonal n (fun s => T (Fin.cons a (Fin.cons b s))) := by
      intro b
      calc
        _ = (((n + 1 : ℕ) : ℂ)) • diagonal n (fun s => T (Fin.cons b (Fin.cons a s))) :=
          ih _ (countSymmetric_slice T hT b)
        _ = _ := congrArg (fun S : Components n => (((n + 1 : ℕ) : ℂ)) • diagonal n S)
          (funext (fun s => countSymmetric_prefix_swap T hT b a s))
    simp_rw [hp]
    have hs : (∑ b : SpinIndex, X b * ((((n + 1 : ℕ) : ℂ)) •
        diagonal n (fun s => T (Fin.cons a (Fin.cons b s))))) =
          (((n + 1 : ℕ) : ℂ)) • diagonal (n + 1) (fun s => T (Fin.cons a s)) := by
      simp only [mul_smul_comm, ← Finset.smul_sum]
      rfl
    rw [hs]
    calc
      _ = ((1 : ℂ) + (((n + 1 : ℕ) : ℂ))) •
          diagonal (n + 1) (fun s => T (Fin.cons a s)) := by rw [add_smul, one_smul]
      _ = _ := by
        congr 1
        push_cast
        ring

theorem normalized_cons_diagonal (n : ℕ) (T : Components (n + 1))
    (hT : CountSymmetric (n + 1) T) (a : SpinIndex) (w : List SpinIndex) :
    normalized (n + 1) (a :: w) (diagonal (n + 1) T) =
      normalized n w (diagonal n (fun s => T (Fin.cons a s))) := by
  simp only [normalized, List.length_cons, wordDerivative]
  rw [pderiv_diagonal n T hT a, wordDerivative_smul]
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ (degree_cast_ne_zero n), mul_one]

/-- Select the actual first remaining slot for each word position. The
invalid degree-zero/nonempty case is excluded by the theorem's length bound. -/
def remainingSlots (n : ℕ) (w : List SpinIndex) : ℕ :=
  match w with
  | [] => n
  | _ :: w => match n with
    | 0 => 0
    | k + 1 => remainingSlots k w
termination_by structural w

theorem remainingSlots_eq_sub (n : ℕ) (w : List SpinIndex) :
    remainingSlots n w = n - w.length := by
  induction w generalizing n with
  | nil => simp [remainingSlots]
  | cons a w ih =>
    cases n with
    | zero => simp [remainingSlots]
    | succ n => simpa [remainingSlots, Nat.add_sub_add_right] using ih n

def selectComponents (n : ℕ) (w : List SpinIndex) (T : Components n) : Components (remainingSlots n w) :=
  match w with
  | [] => T
  | a :: w => match n, T with
    | 0, _ => fun _ => 0
    | k + 1, T => selectComponents k w (fun s => T (Fin.cons a s))
termination_by structural w

theorem selected_countSymmetric (n : ℕ) (w : List SpinIndex) (T : Components n)
    (hT : CountSymmetric n T) : CountSymmetric (remainingSlots n w) (selectComponents n w T) := by
  induction w generalizing n T with
  | nil => exact hT
  | cons a w ih =>
    cases n with
    | zero => intro s t _; rfl
    | succ n => exact ih n _ (countSymmetric_slice T hT a)

/-- The source's normalized word derivative IS literal ordered tensor-slot
selection, including the empty word and saturated h=p case. -/
theorem normalized_word_diagonal (n : ℕ) (w : List SpinIndex) (T : Components n)
    (hT : CountSymmetric n T) (hw : w.length ≤ n) :
    normalized n w (diagonal n T) =
      diagonal (remainingSlots n w) (selectComponents n w T) := by
  induction w generalizing n T with
  | nil => simp [normalized, wordDerivative, selectComponents, remainingSlots]
  | cons a w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      rw [normalized_cons_diagonal n T hT a w]
      exact ih n _ (countSymmetric_slice T hT a) (by
        simp only [List.length_cons] at hw
        omega)

end ProjectiveTwistorEinsteinGerms.TensorSlotDiagonal
end
