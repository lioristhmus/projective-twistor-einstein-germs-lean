module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedAssignmentWeights

open scoped BigOperators
open Function

variable {ι : Type*}

/-- Vandermonde for the original ordered input positions. No bound on arity. -/
theorem choose_sum [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ) :
    (∑ i ∈ s, p i).choose h =
      ∑ a ∈ Finset.piAntidiag s h, ∏ i ∈ s, (p i).choose (a i) := by
  classical
  induction s using Finset.cons_induction generalizing h with
  | empty => cases h <;> simp
  | cons i s hi ih =>
      rw [Finset.sum_cons, Nat.add_choose_eq, Finset.piAntidiag_cons hi,
        Finset.sum_disjiUnion]
      simp only [Finset.sum_map, addRightEmbedding_apply]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ _
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      have hfi : f i = 0 := by
        by_contra hn
        exact hi ((Finset.mem_piAntidiag.mp hf).2 i hn)
      rw [Finset.prod_cons]
      simp only [Pi.add_apply, hfi, ite_true, zero_add]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      simp only [hji, ite_false, add_zero]

/-- The multinomial in the manuscript is the exact integer multinomial,
not an independent upper bound on derivative assignments. -/
theorem multinomial_falling (s : Finset ι) (p a : ι → ℕ) (h : ℕ)
    (ha : ∑ i ∈ s, a i = h) :
    Nat.multinomial s a * (∏ i ∈ s, (p i).descFactorial (a i)) =
      h.factorial * ∏ i ∈ s, (p i).choose (a i) := by
  have hp : (∏ i ∈ s, (p i).descFactorial (a i)) =
      (∏ i ∈ s, (a i).factorial) * ∏ i ∈ s, (p i).choose (a i) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Finset.prod_mul_distrib]
  rw [hp]
  calc
    _ = ((∏ i ∈ s, (a i).factorial) * Nat.multinomial s a) *
        (∏ i ∈ s, (p i).choose (a i)) := by ac_rfl
    _ = _ := by rw [Nat.multinomial_spec, ha]

/-- Falling-factorial Vandermonde, including over-saturated selections. -/
theorem falling_vandermonde [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ) :
    (∑ i ∈ s, p i).descFactorial h =
      ∑ a ∈ Finset.piAntidiag s h,
        Nat.multinomial s a * ∏ i ∈ s, (p i).descFactorial (a i) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, choose_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact (multinomial_falling s p a h (Finset.mem_piAntidiag.mp ha).1).symm

/-- Exactly eq:gg-budget-assignment-weights, with real nonnegative weights. -/
def weight (s : Finset ι) (p : ι → ℕ) (h : ℕ) (a : ι → ℕ) : ℝ :=
  (Nat.multinomial s a : ℝ) *
    (∏ i ∈ s, ((p i).descFactorial (a i) : ℝ)) /
      ((∑ i ∈ s, p i).descFactorial h : ℝ)

theorem weight_nonneg (s : Finset ι) (p : ι → ℕ) (h : ℕ) (a : ι → ℕ) :
    0 ≤ weight s p h a := by
  unfold weight
  positivity

theorem denominator_pos (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : h ≤ ∑ i ∈ s, p i) :
    0 < ((∑ i ∈ s, p i).descFactorial h : ℝ) := by
  exact_mod_cast (Nat.descFactorial_pos.mpr hh)

theorem weight_sum [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : h ≤ ∑ i ∈ s, p i) :
    (∑ a ∈ Finset.piAntidiag s h, weight s p h a) = 1 := by
  have hv : (∑ a ∈ Finset.piAntidiag s h,
      (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((p i).descFactorial (a i) : ℝ)) =
        ((∑ i ∈ s, p i).descFactorial h : ℝ) := by
    exact_mod_cast (falling_vandermonde s p h).symm
  simp only [weight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hv, mul_inv_cancel₀ (ne_of_gt (denominator_pos s p h hh))]

/-- An unavailable choice never creates a fictitious normalized weight. -/
theorem unavailable_weight_zero (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : (∑ i ∈ s, p i) < h) (a : ι → ℕ) : weight s p h a = 0 := by
  simp [weight, Nat.descFactorial_eq_zero_iff_lt.mpr hh]

theorem invalid_weight_zero (s : Finset ι) (p a : ι → ℕ) (h : ℕ)
    (ha : ¬ ∀ i ∈ s, a i ≤ p i) : weight s p h a = 0 := by
  classical
  push Not at ha
  obtain ⟨i, hi, hai⟩ := ha
  have hp : (∏ j ∈ s, ((p j).descFactorial (a j) : ℝ)) = 0 := by
    apply Finset.prod_eq_zero hi
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hai]
  simp [weight, hp]

/-- Saturated and zero-degree factors are retained; unavailable terms omitted. -/
def available [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ) : Finset (ι → ℕ) :=
  (Finset.piAntidiag s h).filter (fun a => ∀ i ∈ s, a i ≤ p i)

theorem available_sum [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : h ≤ ∑ i ∈ s, p i) :
    (∑ a ∈ available s p h, weight s p h a) = 1 := by
  classical
  calc
    _ = ∑ a ∈ Finset.piAntidiag s h, weight s p h a := by
      apply Finset.sum_subset (show available s p h ⊆ Finset.piAntidiag s h from
        Finset.filter_subset _ _)
      intro a ha hnot
      apply invalid_weight_zero s p a h
      intro hv
      exact hnot (Finset.mem_filter.mpr ⟨ha, hv⟩)
    _ = 1 := weight_sum s p h hh

theorem unavailable_empty [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : (∑ i ∈ s, p i) < h) : available s p h = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
  have hs : (∑ i ∈ s, a i) = h := (Finset.mem_piAntidiag.mp ha).1
  have hle : (∑ i ∈ s, a i) ≤ ∑ i ∈ s, p i := Finset.sum_le_sum hp
  exact (Nat.not_le_of_gt hh) (hs ▸ hle)

/-- Convex averaging of scalar budgets has no factor depending on arity. -/
theorem weighted_budget [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (h : ℕ)
    (hh : h ≤ ∑ i ∈ s, p i) (F : (ι → ℕ) → ℝ) (C : ℝ)
    (hF : ∀ a ∈ available s p h, F a ≤ C) :
    (∑ a ∈ available s p h, weight s p h a * F a) ≤ C := by
  calc
    _ ≤ ∑ a ∈ available s p h, weight s p h a * C :=
      Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hF a ha)
        (weight_nonneg s p h a))
    _ = C := by rw [← Finset.sum_mul, available_sum s p h hh, one_mul]

/-- The independent primed/unprimed normalizations still have total weight one. -/
theorem two_spin_sum [DecidableEq ι] (s : Finset ι) (p q : ι → ℕ) (h k : ℕ)
    (hh : h ≤ ∑ i ∈ s, p i) (hk : k ≤ ∑ i ∈ s, q i) :
    (∑ a ∈ available s p h, ∑ b ∈ available s q k,
      weight s p h a * weight s q k b) = 1 := by
  simp only [← Finset.mul_sum, available_sum s q k hk, mul_one,
    available_sum s p h hh]

end ProjectiveTwistorEinsteinGerms.NormalizedAssignmentWeights
end
