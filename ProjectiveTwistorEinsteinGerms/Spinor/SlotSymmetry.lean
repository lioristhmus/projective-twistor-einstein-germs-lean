module

public import ProjectiveTwistorEinsteinGerms.Spinor.MixedRecords
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Two-spinor alternating traces and slot permutations

All spectator slots remain fixed. The transposition and permutation statements
apply to arbitrary slot types, so derivative slots are not truncated to a tested
finite derivative order.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent Equiv
open Function (update update_comm update_eq_self)
open scoped BigOperators

def alternatingTrace (f : SpinIndex → SpinIndex → ℂ) : ℂ :=
  ∑ a, ∑ b, epsilonUpper a b * f a b

theorem alternatingTrace_eq (f : SpinIndex → SpinIndex → ℂ) :
    alternatingTrace f = - f 0 1 + f 1 0 := by
  norm_num [alternatingTrace, Fin.sum_univ_two, epsilonUpper, epsilonLower]
  ring

theorem alternatingTrace_zero_iff (f : SpinIndex → SpinIndex → ℂ) :
    alternatingTrace f = 0 ↔ ∀ a b, f a b = f b a := by
  rw [alternatingTrace_eq]
  constructor
  · intro h a b
    have h01 : f 0 1 = f 1 0 := by linear_combination -h
    fin_cases a <;> fin_cases b <;> simp [h01]
  · intro h
    linear_combination -(h 0 1)

theorem slot_swap_of_trace_zero {ι : Type*} [DecidableEq ι]
    (f : (ι → SpinIndex) → ℂ) {i j : ι} (hij : i ≠ j)
    (ht : ∀ s, alternatingTrace (fun a b => f (update (update s i a) j b)) = 0)
    (s : ι → SpinIndex) : f (s ∘ swap i j) = f s := by
  have h := (alternatingTrace_zero_iff _).mp (ht s) (s j) (s i)
  have hv : update (update s i (s j)) j (s i) = s ∘ swap i j := by
    rw [comp_swap_eq_update]
    exact update_comm hij _ _ _
  rw [hv] at h
  simpa only [update_eq_self] using h

theorem trace_zero_of_slot_swap {ι : Type*} [DecidableEq ι]
    (f : (ι → SpinIndex) → ℂ) {i j : ι} (hij : i ≠ j)
    (hs : ∀ s, f (s ∘ swap i j) = f s) (s : ι → SpinIndex) :
    alternatingTrace (fun a b => f (update (update s i a) j b)) = 0 := by
  apply (alternatingTrace_zero_iff _).mpr
  intro a b
  have h := hs (update (update s i b) j a)
  have hv : (update (update s i b) j a) ∘ swap i j = update (update s i a) j b := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [hij]
    by_cases hkj : k = j
    · subst k
      simp [hij]
    simp [swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  simpa only [hv] using h

theorem permutation_invariant_of_swaps {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → SpinIndex) → ℂ)
    (hs : ∀ i j s, f (s ∘ swap i j) = f s) (σ : Perm ι) (s : ι → SpinIndex) :
    f (s ∘ σ) = f s := by
  induction σ using Perm.swap_induction_on generalizing s with
  | one => rfl
  | swap_mul σ i j _ ih =>
    change f ((s ∘ swap i j) ∘ σ) = f s
    exact (ih (s := s ∘ swap i j)).trans (hs i j s)

theorem swaps_invariant_of_star {ι : Type*} [DecidableEq ι]
    (f : (ι → SpinIndex) → ℂ) (o : ι)
    (hs : ∀ i s, f (s ∘ swap i o) = f s) (i j : ι) (s : ι → SpinIndex) :
    f (s ∘ swap i j) = f s := by
  by_cases hij : i = j
  · subst j
    simp
  by_cases hio : i = o
  · subst i
    simpa only [swap_comm] using hs j s
  by_cases hjo : j = o
  · subst j
    exact hs i s
  have he : swap i o * swap j o * swap i o = swap i j := by
    simpa only [swap_comm o i] using
      (swap_mul_swap_mul_swap (x := j) (y := o) (z := i) hjo (Ne.symm hij))
  rw [← he]
  change f (((s ∘ swap i o) ∘ swap j o) ∘ swap i o) = f s
  exact (hs i ((s ∘ swap i o) ∘ swap j o)).trans
    ((hs j (s ∘ swap i o)).trans (hs i s))

end ProjectiveTwistorEinsteinGerms.Spinor
