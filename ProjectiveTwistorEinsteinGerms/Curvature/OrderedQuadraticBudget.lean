module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedQuadraticBudget

open scoped BigOperators

/-- Reverse one finite ordered summation index, without sorting input factors. -/
def reverseFin (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun i := ⟨n - i.val, by omega⟩
  invFun i := ⟨n - i.val, by omega⟩
  left_inv i := by apply Fin.ext; simp only; omega
  right_inv i := by apply Fin.ext; simp only; omega

theorem reverseFin_val (n : ℕ) (i : Fin (n + 1)) :
    ((reverseFin n) i).val = n - i.val := rfl

theorem fin_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i : Fin n, f i.val) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
      simpa only [Fin.val_castSucc, Fin.val_last] using congrArg (fun x => x + f n) ih

def weightedChoose (j k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), (k - i + 2) * (i + j).choose j

theorem weightedChoose_exact (j k : ℕ) :
    weightedChoose j k = (k + j + 2).choose (j + 2) + (k + j + 1).choose (j + 1) := by
  induction k with
  | zero => simp [weightedChoose]
  | succ k ih =>
      have hs : (∑ i ∈ Finset.range (k + 1), (k + 1 - i + 2) * (i + j).choose j) =
          weightedChoose j k + ∑ i ∈ Finset.range (k + 1), (i + j).choose j := by
        unfold weightedChoose
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hk : i ≤ k := by have hi' := Finset.mem_range.mp hi; omega
        have he : k + 1 - i + 2 = (k - i + 2) + 1 := by omega
        rw [he, add_mul, one_mul]
      change (∑ i ∈ Finset.range (k + 1 + 1), (k + 1 - i + 2) * (i + j).choose j) = _
      rw [Finset.sum_range_succ, hs, ih, Nat.sum_range_add_choose]
      simp only [Nat.sub_self, Nat.zero_add]
      have h1 : (k + 1 + j).choose j + (k + j + 1).choose (j + 1) =
          (k + j + 2).choose (j + 1) := by
        rw [show k + 1 + j = k + j + 1 by omega]
        exact (Nat.choose_succ_succ' (k + j + 1) j).symm
      have h2 : (k + j + 2).choose (j + 1) + (k + j + 2).choose (j + 2) =
          (k + 1 + j + 2).choose (j + 2) := by
        rw [show k + 1 + j + 2 = k + j + 2 + 1 by omega]
        exact (Nat.choose_succ_succ' (k + j + 2) (j + 1)).symm
      rw [show k + 1 + j + 1 = k + j + 2 by omega]
      omega

/-- The exact order-t source sum of Theorem B.4, with t=i+1. -/
def quadraticSource (r j : ℕ) : ℕ :=
  ∑ i : Fin (r - j), (i.val + 2) * (r - (i.val + 1)).choose j

theorem quadraticSource_exact (j k : ℕ) :
    quadraticSource (j + k + 1) j =
      (j + k + 2).choose (j + 2) + (j + k + 1).choose (j + 1) := by
  unfold quadraticSource
  rw [show j + k + 1 - j = k + 1 by omega]
  calc
    _ = ∑ i : Fin (k + 1),
        (((reverseFin k) i).val + 2) * (j + k + 1 - (((reverseFin k) i).val + 1)).choose j :=
      ((reverseFin k).sum_comp _).symm
    _ = ∑ i : Fin (k + 1), (k - i.val + 2) * (i.val + j).choose j := by
      apply Finset.sum_congr rfl
      intro i _
      have he : j + k + 1 - (k - i.val + 1) = i.val + j := by omega
      rw [reverseFin_val, he]
    _ = weightedChoose j k :=
      fin_sum_range (k + 1) (fun i => (k - i + 2) * (i + j).choose j)
    _ = _ := by simpa only [Nat.add_comm j k] using weightedChoose_exact j k

theorem quadraticSource_paper (r j k : ℕ) (hr : 0 < r) (hjk : j + k = r - 1) :
    quadraticSource r j = (r + 1).choose (j + 2) + r.choose (j + 1) := by
  have he : r = j + k + 1 := by omega
  subst r
  exact quadraticSource_exact j k

theorem choose_factorial_real (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj

theorem first_binomial_normalized (j k : ℕ) :
    ((j + k + 1).choose (j + 1) : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) /
        ((j + k + 1).factorial : ℝ) = 1 / ((j + 1 : ℕ) : ℝ) := by
  have h := choose_factorial_real (j + k + 1) (j + 1) (by omega)
  rw [show j + k + 1 - (j + 1) = k by omega, Nat.factorial_succ] at h
  have hf : ((j + k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h
  apply (div_eq_div_iff hf hj).mpr
  push_cast
  nlinarith only [h]

theorem second_binomial_normalized (j k : ℕ) :
    ((j + k + 2).choose (j + 2) : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) /
        ((j + k + 1).factorial : ℝ) =
      ((j + k + 2 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
  have h := choose_factorial_real (j + k + 2) (j + 2) (by omega)
  rw [show j + k + 2 - (j + 2) = k by omega, Nat.factorial_succ,
    Nat.factorial_succ] at h
  have ht : (j + k + 2).factorial = (j + k + 2) * (j + k + 1).factorial :=
    Nat.factorial_succ (j + k + 1)
  rw [ht] at h
  have hf : ((j + k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hj : (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  push_cast at h
  apply (div_eq_div_iff hf hj).mpr
  push_cast
  nlinarith only [h]

/-- Exact factorial normalization, with the original j+k=r-1 index relation. -/
theorem quadraticSource_normalized (j k : ℕ) :
    (quadraticSource (j + k + 1) j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) /
        ((j + k + 1).factorial : ℝ) =
      ((j + k + 2 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) +
        1 / ((j + 1 : ℕ) : ℝ) := by
  rw [quadraticSource_exact, Nat.cast_add, add_mul, add_mul, add_div,
    first_binomial_normalized, second_binomial_normalized]

theorem quadraticSource_normalized_le (j k : ℕ) :
    (quadraticSource (j + k + 1) j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) /
        ((j + k + 1).factorial : ℝ) ≤ 2 * ((j + k + 1 : ℕ) : ℝ) := by
  rw [quadraticSource_normalized]
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have hd : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 : ((j + k + 2 : ℕ) : ℝ) /
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤ ((j + k + 2 : ℕ) : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  have hjge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have h2 : 1 / ((j + 1 : ℕ) : ℝ) ≤ (1 : ℝ) := (div_le_one hj).mpr hjge
  push_cast at h1 h2 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]

theorem quadraticSource_mass_bound (C : ℝ) (hC : 0 ≤ C) (j k : ℕ) :
    C * ((quadraticSource (j + k + 1) j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) /
      ((j + k + 1).factorial : ℝ)) ≤ 2 * C * ((j + k + 1 : ℕ) : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (quadraticSource_normalized_le j k) hC
  nlinarith only [h]

end ProjectiveTwistorEinsteinGerms.OrderedQuadraticBudget
end
