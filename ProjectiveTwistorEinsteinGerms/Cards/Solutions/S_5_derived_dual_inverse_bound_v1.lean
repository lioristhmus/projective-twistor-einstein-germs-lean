module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_inverse_bound

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(r+4-j)! j! ≤ (r+1)(r+2)(r+3)(r+4) 2^r (r-a)! a!` for `a ≤ r`, `j ≤ r + 4`. -/
theorem S_5_derived_dual_inverse_bound_v1.nat_le {r a j : ℕ} (ha : a ≤ r) (hj : j ≤ r + 4) :
    Nat.factorial (r + 4 - j) * Nat.factorial j ≤
      (r + 1) * (r + 2) * (r + 3) * (r + 4) * 2 ^ r *
        (Nat.factorial (r - a) * Nat.factorial a) := by
  have e1 := Nat.choose_mul_factorial_mul_factorial hj
  have h1 : Nat.factorial (r + 4 - j) * Nat.factorial j ≤ Nat.factorial (r + 4) := by
    calc Nat.factorial (r + 4 - j) * Nat.factorial j
        = 1 * (Nat.factorial j * Nat.factorial (r + 4 - j)) := by ring
      _ ≤ (r + 4).choose j * (Nat.factorial j * Nat.factorial (r + 4 - j)) :=
          Nat.mul_le_mul (Nat.choose_pos hj) le_rfl
      _ = Nat.factorial (r + 4) := by rw [← e1]; ring
  have e2 : Nat.factorial (r + 4) = (r + 1) * (r + 2) * (r + 3) * (r + 4) * Nat.factorial r := by
    rw [show r + 4 = r + 3 + 1 from rfl, Nat.factorial_succ (r + 3),
      show r + 3 = r + 2 + 1 from rfl, Nat.factorial_succ (r + 2),
      show r + 2 = r + 1 + 1 from rfl, Nat.factorial_succ (r + 1), Nat.factorial_succ r]
    ring
  have e3 := Nat.choose_mul_factorial_mul_factorial ha
  have h3 : Nat.factorial r ≤ 2 ^ r * (Nat.factorial (r - a) * Nat.factorial a) := by
    calc Nat.factorial r = r.choose a * (Nat.factorial (r - a) * Nat.factorial a) := by
          rw [← e3]; ring
      _ ≤ 2 ^ r * (Nat.factorial (r - a) * Nat.factorial a) :=
          Nat.mul_le_mul (Nat.choose_le_two_pow r a) le_rfl
  calc Nat.factorial (r + 4 - j) * Nat.factorial j ≤ Nat.factorial (r + 4) := h1
    _ = (r + 1) * (r + 2) * (r + 3) * (r + 4) * Nat.factorial r := e2
    _ ≤ (r + 1) * (r + 2) * (r + 3) * (r + 4) * (2 ^ r * (Nat.factorial (r - a) * Nat.factorial a)) :=
        Nat.mul_le_mul le_rfl h3
    _ = (r + 1) * (r + 2) * (r + 3) * (r + 4) * 2 ^ r *
          (Nat.factorial (r - a) * Nat.factorial a) := by ring

theorem S_5_derived_dual_inverse_bound_v1 : T_5_derived_dual_inverse_bound := by
  unfold T_5_derived_dual_inverse_bound
  intro d r a j ha hj
  unfold derivedDualInverseArray
  have hA : (0 : ℝ) < ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ hA]
  exact_mod_cast S_5_derived_dual_inverse_bound_v1.nat_le ha hj

end ProjectiveTwistorEinsteinGerms.Cards
