module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_forward_bound

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(r-a)! a! ≤ 2^{r+4} (r+4-j)! j!` for `a ≤ r`, `j ≤ r + 4`. -/
theorem S_5_derived_dual_forward_bound_v1.nat_le {r a j : ℕ} (ha : a ≤ r) (hj : j ≤ r + 4) :
    Nat.factorial (r - a) * Nat.factorial a ≤
      2 ^ (r + 4) * (Nat.factorial (r + 4 - j) * Nat.factorial j) := by
  have e1 := Nat.choose_mul_factorial_mul_factorial ha
  have h1 : Nat.factorial (r - a) * Nat.factorial a ≤ Nat.factorial r := by
    calc Nat.factorial (r - a) * Nat.factorial a
        = 1 * (Nat.factorial a * Nat.factorial (r - a)) := by ring
      _ ≤ r.choose a * (Nat.factorial a * Nat.factorial (r - a)) :=
          Nat.mul_le_mul (Nat.choose_pos ha) le_rfl
      _ = Nat.factorial r := by rw [← e1]; ring
  have h2 : Nat.factorial r ≤ Nat.factorial (r + 4) := Nat.factorial_le (Nat.le_add_right r 4)
  have e2 := Nat.choose_mul_factorial_mul_factorial hj
  have h3 : Nat.factorial (r + 4) ≤ 2 ^ (r + 4) * (Nat.factorial (r + 4 - j) * Nat.factorial j) := by
    calc Nat.factorial (r + 4) = (r + 4).choose j * (Nat.factorial (r + 4 - j) * Nat.factorial j) := by
          rw [← e2]; ring
      _ ≤ 2 ^ (r + 4) * (Nat.factorial (r + 4 - j) * Nat.factorial j) :=
          Nat.mul_le_mul (Nat.choose_le_two_pow (r + 4) j) le_rfl
  exact h1.trans (h2.trans h3)

theorem S_5_derived_dual_forward_bound_v1 : T_5_derived_dual_forward_bound := by
  unfold T_5_derived_dual_forward_bound
  intro c r a j ha hj
  unfold derivedDualArray
  rw [ite_eq_left (Nat.le_add_left 4 r), Nat.add_sub_cancel]
  unfold derivedDualMultiplier
  have hB : (0 : ℝ) < ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ hB]
  exact_mod_cast S_5_derived_dual_forward_bound_v1.nat_le ha hj

end ProjectiveTwistorEinsteinGerms.Cards
